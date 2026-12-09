import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Trace on the image of a raising operator

A nondegenerate form on the ambient space transfers to the raising image when
the raising operator is skew with respect to the form. The Cartan operator
acts on this new form with the commutator weight.
-/

noncomputable section

open Module

namespace Langlands.LinearAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Transfer the left argument of a bilinear form through a section of the
range factorization and restrict the right argument to the range. -/
def raisingRangeForm (β : LinearMap.BilinForm k V) (A : End k V) :
    LinearMap.BilinForm k A.range :=
  β.comp (A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict).choose
    A.range.subtype

/-- For a skew raising operator the transferred form is independent of the
chosen lifts. -/
theorem raisingRangeForm_apply (β : LinearMap.BilinForm k V) (A : End k V)
    (hA : ∀ x y, β (A x) y + β x (A y) = 0) (x : V) (y : A.range) :
    raisingRangeForm β A (A.rangeRestrict x) y = β x y := by
  let s := (A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict).choose
  have hs : A.rangeRestrict.comp s = LinearMap.id :=
    (A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict).choose_spec
  have hsx : A (s (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict x))
  obtain ⟨z, hz⟩ := y.property
  change β (s (A.rangeRestrict x)) (y : V) = β x y
  rw [← hz]
  have h := hA (s (A.rangeRestrict x)) z
  rw [hsx] at h
  linear_combination h - hA x z

/-- Skewness and nondegeneracy on the ambient space give nondegeneracy of
the transferred form on the raising image. -/
theorem raisingRangeForm_nondegenerate [FiniteDimensional k V]
    {β : LinearMap.BilinForm k V} (hβ : β.Nondegenerate) {A : End k V}
    (hA : ∀ x y, β (A x) y + β x (A y) = 0) : (raisingRangeForm β A).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro v hv
  obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.mp A.range_rangeRestrict v
  apply Subtype.ext
  change A x = 0
  apply hβ.1
  intro y
  have h := hv (A.rangeRestrict y)
  rw [raisingRangeForm_apply β A hA] at h
  change β x (A y) = 0 at h
  simpa only [h, add_zero] using hA x y

/-- If an operator acts on a nondegenerate bilinear form with scalar weight
`c`, twice its trace is `c` times the dimension. -/
theorem two_mul_trace_eq_of_bilinFormWeight [FiniteDimensional k V]
    {β : LinearMap.BilinForm k V} (hβ : β.Nondegenerate) {T : End k V} {c : k}
    (hT : ∀ x y, β (T x) y + β x (T y) = c * β x y) :
    2 * LinearMap.trace k V T = c * (Module.finrank k V : k) := by
  let e := β.toDual hβ
  let D : End k V := c • 1 - T
  have hconj : e.conj T = Module.Dual.transpose D := by
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro y
    change β (T (e.symm z)) y = z (D y)
    have he : β (e.symm z) (D y) = z (D y) :=
      LinearMap.congr_fun (e.apply_symm_apply z) (D y)
    rw [← he]
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, smul_eq_mul]
    linear_combination hT (e.symm z) y
  have ht := LinearMap.trace_conj' T e
  rw [hconj, LinearMap.trace_transpose'] at ht
  simp only [D, map_sub, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  linear_combination -ht

/-- If `[H,A] = c A` and both operators are skew for a nondegenerate form,
then twice the trace of `H` on the raising image is `c` times its dimension. -/
theorem two_mul_trace_restrict_raise_range [FiniteDimensional k V]
    {β : LinearMap.BilinForm k V} (hβ : β.Nondegenerate) {A H : End k V} {c : k}
    (hA : ∀ x y, β (A x) y + β x (A y) = 0)
    (hH : ∀ x y, β (H x) y + β x (H y) = 0)
    (hcomm : H * A = A * H + c • A)
    (hrange : ∀ x ∈ A.range, H x ∈ A.range) :
    2 * LinearMap.trace k A.range (H.restrict hrange) = c * (Module.finrank k A.range : k) := by
  apply two_mul_trace_eq_of_bilinFormWeight (raisingRangeForm_nondegenerate hβ hA)
  intro x y
  obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.mp A.range_rangeRestrict x
  have hHv : H.restrict hrange (A.rangeRestrict v) = A.rangeRestrict (H v + c • v) := by
    apply Subtype.ext
    change H (A v) = A (H v + c • v)
    simpa only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul] using LinearMap.congr_fun hcomm v
  rw [hHv, raisingRangeForm_apply β A hA, raisingRangeForm_apply β A hA,
    raisingRangeForm_apply β A hA]
  change β (H v + c • v) y + β v (H y) = _
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left]
  linear_combination hH v y

end Langlands.LinearAlgebra
