import Mathlib

/-!
# A271564: Number of 6's found in the first differences of a reduced residue system modulo a primorial p#.

Source: https://oeis.org/A271564
Credit: @Siro213-extreme

The entry defines a "6" as a start residue `k` modulo `p#` such that `k` and `k+6` are
coprime to `p#`, while each of `k+1, ..., k+5` shares a factor with `p#`.  The FORMULA
section states `a(n) = 2 * prod (p - 2) - 2 * prod (p - 3)`, the products running over
the primes `p > 3` up to the `n`-th prime; the values for `2#` and `3#` are `0` by the
entry's convention.  The final sentence about sexy primes is a qualitative remark, not a
quantitative claim, so the formula is the statement formalized here.
-/

namespace OMA.S_oeis_a271564

/-- The product of the first `n` primes (`p_n#`, where `p_n` is the `n`-th prime). -/
noncomputable def primorial (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The reduced residues modulo `m`, represented in `[0, m)`. -/
def reducedResidues (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun k => Nat.Coprime k m)

/-- The number of "6's" in the reduced residue system modulo `m`: starts `k` with
`k` and `k+6` coprime to `m`, while `k+1, ..., k+5` are not coprime to `m`. -/
noncomputable def sixes (m : ℕ) : ℕ := by
  classical
  exact ((reducedResidues m).filter (fun k =>
    Nat.Coprime (k + 6) m ∧ ∀ i ∈ Finset.Icc 1 5, ¬ Nat.Coprime (k + i) m)).card

/-- The primes greater than `3` among the first `n` primes. -/
noncomputable def primesAbove3 (n : ℕ) : Finset ℕ :=
  ((Finset.range n).image (Nat.nth Nat.Prime)).filter (fun p => 3 < p)

/-- A271564: the number of 6's modulo `p_n#`.  The entry sets the values for `2#` and
`3#` to `0`. -/
noncomputable def a (n : ℕ) : ℕ := if n ≤ 2 then 0 else sixes (primorial n)

/-- The formula in the OEIS entry: `a(n) = 2 * prod (p - 2) - 2 * prod (p - 3)`,
the products running over the primes `p > 3` up to the `n`-th prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = if n ≤ 2 then 0 else
      2 * (∏ p ∈ primesAbove3 n, (p - 2)) - 2 * (∏ p ∈ primesAbove3 n, (p - 3)) := by
  sorry

end OMA.S_oeis_a271564
