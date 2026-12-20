import Langlands.Endoscopy.GenericIntertwining.ClassicalLine

/-! # Constructing a signed table from the positive steps -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct SignedPermutation ClassicalTable

/-- Supply the direct and dual functions together for each positive step.
The residual dimension and extension constant are common to the single-block steps. -/
structure SignedFactors (m : ℕ) where
  pair : ↥(pairs m) → Bool → GradedFactor
  block : Fin m → ClassicalMaximal
  n₀ : ℕ
  extension : ℂˣ
  dim : ∀ i, (block i).n₀ = n₀
  ext : ∀ i, (block i).extension = extension

namespace SignedFactors

variable {m : ℕ} (x : SignedFactors m)

/-- Reorder two indices and take the dual precisely when the first block
in increasing order occurs with a negative coefficient. -/
def ordered (i j : Index m) : RegularL :=
  if h : i.1 < j.1 then
    let g := x.pair ⟨(i.1, j.1), mem_pairs.mpr h⟩ (i.2 ^^ j.2)
    if i.2 then g.dual else g.L
  else if h : j.1 < i.1 then
    let g := x.pair ⟨(j.1, i.1), mem_pairs.mpr h⟩ (j.2 ^^ i.2)
    if j.2 then g.L else g.dual
  else ⟨Langlands.LocalFactor.ReciprocalEntire.one, one_ne_zero⟩

/-- Only the epsilon entries at positive roots are evaluated in `ClassicalTable.step`. -/
def table : ClassicalTable m where
  pair := x.ordered
  pairEps i j := if h : i.1 < j.1 then
      (x.pair ⟨(i.1, j.1), mem_pairs.mpr h⟩ (i.2 ^^ j.2)).eps
    else SpectralStep.one.epsilon
  tensor i := if i.2 then (x.block i.1).tensor.dual else (x.block i.1).tensor.L
  second i := if i.2 then (x.block i.1).second.dual else (x.block i.1).second.L
  tensorEps i := (x.block i).tensor.eps
  secondEps i := (x.block i).second.eps
  rank i := (x.block i).k
  n₀ := x.n₀
  extension := x.extension
  weyl i := (x.block i).weyl

theorem exchange (p : ↥(pairs m)) (b : Bool) :
    x.table.exchange (p.val.1, false) (p.val.2, b) = x.pair p b := by
  have h := mem_pairs.mp p.property
  simp [ClassicalTable.exchange, table, ordered, h, h.not_gt]

theorem maximal (i : Fin m) : x.table.maximal i = x.block i := by
  simp only [ClassicalTable.maximal, table, Bool.false_eq_true, ite_false, ite_true,
    ← x.dim i, ← x.ext i]

/-- Simultaneous sign reversal is index exchange. This equality holds for
the entire Euler factors, before evaluation at one. -/
theorem reverse (i j : Fin m) (a b : Bool) :
    x.ordered (i, !a) (j, !b) = x.ordered (j, b) (i, a) := by
  rcases lt_trichotomy i j with h | h | h
  · cases a <;> cases b <;> simp [ordered, h, h.not_gt]
  · subst j; simp [ordered]
  · cases a <;> cases b <;> simp [ordered, h, h.not_gt]

private theorem reverse_act (σ : SignedPermutation m) (i j : Fin m) (a b : Bool) :
    x.table.W (σ.act (i, !a)) (σ.act (j, !b)) = x.table.W (σ.act (j, b)) (σ.act (i, a)) := by
  have neg (c d : Bool) : (c ^^ !d) = !(c ^^ d) := by cases c <;> cases d <;> rfl
  simp only [act, neg]
  exact congrArg RegularL.value (x.reverse _ _ _ _)

/-- It suffices to compare increasing pairs under the signed permutation.
No second comparison with the two indices reversed is necessary. -/
theorem stable (σ : SignedPermutation m)
    (hp : ∀ i j, i < j → ∀ a b, x.table.W (σ.act (i, a)) (σ.act (j, b)) =
      x.table.W (i, a) (j, b))
    (hs : ∀ i, x.table.D (σ.act i) = x.table.D i) : x.table.Stable σ where
  pairs := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hp i j hlt a b
    · rw [← x.reverse_act σ j i b a, hp j i hgt]
      exact congrArg RegularL.value (x.reverse j i b a)
  dual i j _ a b := congrArg RegularL.value (x.reverse i j a b)
  residual := hs

end SignedFactors

end Langlands.Endoscopy.GenericIntertwining
