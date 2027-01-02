import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergShape
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergFibre
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDirectionCoverage
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayExponential

/-! # The two unitary root spaces in a Heisenberg triple -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalAdjoint ClassicalForm
open ArchimedeanClassical
open scoped Classical Pointwise _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local implicit_reducible] Kind.dim

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} (T : Triple n) {L : Levi .linear n} {S : ParabolicPair (unitaryReal n)}
  (J : RootModel L S) (hs : RootModel.SplitShape L S) (ht : Twist.unitary.Fits L)
  (hl : Function.Injective L.level)

/-- The weight of the short plane, read directly from the first diagonal entry of the triple. -/
def shortRoot (S : ParabolicPair (unitaryReal n)) : Module.Dual ℝ S.splitPart :=
  Complex.reLm.comp ((Matrix.entryLinearMap ℝ ℂ T.i T.i).comp S.splitPart.subtype)

private theorem eval_matrix {y : Lattice n} (hy : y ∈ L.splitCenter) :
    S.splitPart.subtype (J.matrices.eval y) =
      Matrix.diagonal fun k : Fin n => algebraMap ℝ ℂ (y k : ℝ) := by
  refine (J.matrices.coe_eval hy).trans ?_
  change (Matrix.diagonal fun k : Fin n => algebraMap ℝ ℂ (exponent .linear y k : ℝ)) = _
  simp only [linear_exponent]

theorem shortRoot_eval {y : Lattice n} (hy : y ∈ L.splitCenter) :
    T.shortRoot S (J.matrices.eval y) = (y T.i : ℝ) := by
  change ((S.splitPart.subtype (J.matrices.eval y)) T.i T.i).re = _
  rw [eval_matrix J hy, Matrix.diagonal_apply_eq]
  exact Complex.ofReal_re _

include hs in
theorem mem_root_iff {γ : Module.Dual ℝ S.splitPart} {X : Mat n}
    (hx : X ∈ (unitaryReal n).lieAlgebra) : X ∈ S.rootSpace γ ↔
    ∀ k l, X k l ≠ 0 → ∀ y ∈ L.splitCenter,
      γ (J.matrices.eval y) = (y k : ℝ) - (y l : ℝ) := by
  let A : S.splitPart →ₗ[ℝ] Mat n :=
    (LinearMap.mulRight ℝ X - LinearMap.mulLeft ℝ X).comp S.splitPart.subtype
  let B : S.splitPart →ₗ[ℝ] Mat n := γ.smulRight X
  have he (k l : Fin n) {y : Lattice n} (hy : y ∈ L.splitCenter) :
      A (J.matrices.eval y) k l = B (J.matrices.eval y) k l ↔
        algebraMap ℝ ℂ ((y k : ℝ) - (y l : ℝ)) * X k l =
          algebraMap ℝ ℂ (γ (J.matrices.eval y)) * X k l := by
    change ((S.splitPart.subtype (J.matrices.eval y)) * X - X * (S.splitPart.subtype (J.matrices.eval y))) k l =
      (γ (J.matrices.eval y) • X) k l ↔ _
    rw [eval_matrix J hy, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, Algebra.smul_def, mul_comm (X k l), ← sub_mul,
      map_sub]
  constructor
  · intro h k l hkl y hy
    apply (algebraMap ℝ ℂ).injective
    exact (mul_right_cancel₀ hkl ((he k l hy).mp (congrArg (fun M : Mat n => M k l)
      ((S.mem_rootSpace.mp h).2 (J.matrices.eval y))))).symm
  · intro h
    suffices A = B from S.mem_rootSpace.mpr ⟨hx, fun H => LinearMap.congr_fun this H⟩
    refine LinearMap.ext_on_range (v := fun y : L.splitCenter => J.matrices.eval y.val)
      (J.spans hs) ?_
    intro y
    ext k l : 1
    apply (he k l y.property).mpr
    by_cases hkl : X k l = 0
    · rw [hkl, mul_zero, mul_zero]
    · rw [h k l hkl _ y.property]

include J ht hs in
theorem plane_mem (z : ℂ) : T.upper (z, 0) ∈ S.rootSpace (T.shortRoot S) := by
  rw [mem_root_iff J hs (T.upper_mem_lie _)]
  intro k l he y hy
  rw [T.shortRoot_eval J hy]
  have hj := congrFun (middle_axis ht T.fixed) y
  have hi := congrFun (reversed_axis ht T.i) y
  rw [axis_eval _ hy, Pi.zero_apply] at hj
  rw [axis_eval _ hy, Pi.neg_apply, axis_eval _ hy] at hi
  rcases T.upper_positions _ _ _ he with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩, _⟩ | ⟨_, _, h⟩
  · simp [hj]
  · simp [hj, hi]
  · exact (h rfl).elim

include J ht hs in
theorem line_mem (t : ℝ) : T.upper (0, t) ∈ S.rootSpace ((2 : ℝ) • T.shortRoot S) := by
  rw [mem_root_iff J hs (T.upper_mem_lie _)]
  intro k l he y hy
  rw [LinearMap.smul_apply, T.shortRoot_eval J hy, smul_eq_mul]
  have hi := congrFun (reversed_axis ht T.i) y
  rw [axis_eval _ hy, Pi.neg_apply, axis_eval _ hy] at hi
  rcases T.upper_positions _ _ _ he with ⟨_, h⟩ | ⟨rfl, rfl, _⟩
  · exact (h rfl).elim
  · rw [hi, Int.cast_neg, sub_neg_eq_add, two_mul]

include J ht hl in
theorem shortRoot_ne_zero : T.shortRoot S ≠ 0 := by
  intro h
  have hy := test_mem ht hl T.i
  have eq := T.shortRoot_eval J hy
  rw [h, LinearMap.zero_apply, ← axis_eval _ hy, test_axis ht hl T.ne_rev,
    ite_eq_left rfl, Int.cast_one] at eq
  exact zero_ne_one eq

include J ht hl hs in
theorem short_isRoot : S.IsRoot (T.shortRoot S) := by
  refine ⟨T.shortRoot_ne_zero J ht hl, fun h => ?_⟩
  have hp := T.plane_mem J hs ht 1
  rw [h, Submodule.mem_bot] at hp
  have he := T.upper_plane (1,0)
  rw [hp, Matrix.zero_apply] at he
  simp at he

include J ht hl hs in
theorem line_isRoot : S.IsRoot ((2 : ℝ) • T.shortRoot S) := by
  refine ⟨smul_ne_zero (by norm_num) (T.shortRoot_ne_zero J ht hl), fun h => ?_⟩
  have hm := T.line_mem J hs ht 1
  rw [h, Submodule.mem_bot] at hm
  have he := T.upper_line (0,1)
  rw [hm, Matrix.zero_apply] at he
  have hc : T.coeff 2 ≠ 0 := fun hz => by simpa [hz] using T.coeff_sq 2
  simp [hc] at he

include J hs ht hl in
theorem upper_mem_raySpace (x : ℂ × ℝ) : T.upper x ∈ S.raySpace (S.rootRay (T.shortRoot S)) := by
  have hp : T.shortRoot S ∈ S.rayRoots (S.rootRay (T.shortRoot S)) :=
    S.mem_rayRoots.mpr ⟨T.short_isRoot J hs ht hl, rfl⟩
  have hc : (2 : ℝ) • T.shortRoot S ∈ S.rayRoots (S.rootRay (T.shortRoot S)) :=
    S.mem_rayRoots.mpr ⟨T.line_isRoot J hs ht hl, S.rootRay_pos_smul (by norm_num) _⟩
  rw [show x = (x.1, (0 : ℝ)) + ((0 : ℂ), x.2) by simp, map_add]
  exact Submodule.add_mem _ ((le_biSup (fun γ => S.rootSpace γ) hp) (T.plane_mem J hs ht _))
    ((le_biSup (fun γ => S.rootSpace γ) hc) (T.line_mem J hs ht _))

include hs ht hl in
/-- Both choices of nonfixed endpoint give the direction specified by the root model. -/
theorem shortRoot_ray (hL : L.Standard) :
    S.rootRay (J.readsRoots.root (restrict L (axis T.i))) = S.rootRay (T.shortRoot S) := by
  have hb : restrict L (axis T.i) ∈ positiveWeights L ∪ -positiveWeights L := by
    rcases lt_or_gt_of_ne T.ne with hi | hi
    · exact Finset.mem_union_left _ (positive_chain ht hl hi T.fixed).1
    · have hr : T.i.rev < T.j := by
        have hj := T.fixed
        rw [Fin.ext_iff, Fin.val_rev] at hj
        rw [Fin.lt_def, Fin.val_rev]
        omega
      exact Finset.mem_union_right _ (Finset.mem_neg.mpr
        ⟨_, (positive_chain ht hl hr T.fixed).1, by rw [reversed_axis ht, neg_neg]⟩)
  obtain ⟨_, r, hr, he⟩ := J.readsRoots.root_spec hL hb
  have heq : J.readsRoots.root (restrict L (axis T.i)) = r • T.shortRoot S := by
    refine LinearMap.ext_on_range (v := fun y : L.splitCenter => J.matrices.eval y.val)
      (J.spans hs) ?_
    intro y
    rw [he _ y.property, LinearMap.smul_apply, T.shortRoot_eval J y.property,
      smul_eq_mul, ← axis_eval T.i y.property]
  rw [heq, S.rootRay_pos_smul hr]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple
