import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReverseDilation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAlignment

/-! # Direct sum of inversion spaces for a length-additive product -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive Module

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

namespace WeylLift

open private rootSpace_transport from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives

variable (w : WeylLift P Q)

theorem rootSpace_le_reverse {β : Dual ℝ Q.splitPart} (hβ : β ∈ w.inverseLift.inversions) :
    Q.rootSpace β ≤ w.reverseSpace := by
  rw [w.reverseSpace_eq_biSup]
  exact le_biSup _ hβ

theorem ad_rootSpace_le (β : Dual ℝ P.splitPart) :
    P.rootSpace β ≤ (Q.rootSpace (w.split.dualMap β)).comap (R.ad w.rep) := by
  apply Submodule.map_le_iff_le_comap.mp
  simpa only [inverseLift, LinearEquiv.symm_symm, inv_inv] using
    (rootSpace_transport w.inverseLift β).le

end WeylLift

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {c : WeylLift P S} (p : Product a b c)

include p in
theorem split_symm_eq (X : P.splitPart) : c.split.symm X = b.split.symm (a.split.symm X) := by
  apply c.split.injective
  rw [LinearEquiv.apply_symm_apply, p.split_eq, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

include p in
theorem right_inversion (h : a.NoCancellation b) {β : Dual ℝ S.splitPart}
    (hβ : β ∈ b.inverseLift.inversions) : β ∈ c.inverseLift.inversions := by
  have hg : -b.split.symm.dualMap β ∈ b.inversions := by
    refine ⟨⟨Q.isRoot_neg (b.isRoot_split hβ.1.1), neg_pos.mpr hβ.2⟩, ?_⟩
    change -β (b.split.symm (b.split S.regularElement)) < 0
    rw [LinearEquiv.symm_apply_apply]
    exact neg_lt_zero.mpr hβ.1.2
  refine ⟨hβ.1, ?_⟩
  change β (c.split.symm P.regularElement) < 0
  rw [p.split_symm_eq]
  exact neg_pos.mp (h _ hg)

include p in
theorem left_inversion (h : a.NoCancellation b) {α : Dual ℝ Q.splitPart}
    (hα : α ∈ a.inverseLift.inversions) : b.split.dualMap α ∈ c.inverseLift.inversions := by
  have hr : S.IsRoot (b.split.dualMap α) := b.inverseLift.isRoot_split hα.1.1
  refine ⟨⟨hr, ?_⟩, ?_⟩
  · rcases (S.isRoot_apply_regularElement_ne_zero hr).lt_or_gt with hl|hg
    · exact ((h α ⟨hα.1, hl⟩).not_gt hα.2).elim
    · exact hg
  · change α (b.split (c.split.symm P.regularElement)) < 0
    rw [p.split_symm_eq, LinearEquiv.apply_symm_apply]
    exact hα.2

include p in
theorem inversion_cases {β : Dual ℝ S.splitPart} (hβ : β ∈ c.inverseLift.inversions) :
    b.split.symm.dualMap β ∈ a.inverseLift.inversions ∨ β ∈ b.inverseLift.inversions := by
  have hr := b.isRoot_split hβ.1.1
  rcases (Q.isRoot_apply_regularElement_ne_zero hr).lt_or_gt with hl|hg
  · exact .inr ⟨hβ.1, hl⟩
  · left
    refine ⟨⟨hr, hg⟩, ?_⟩
    change β (b.split.symm (a.split.symm P.regularElement)) < 0
    rw [← p.split_symm_eq]
    exact hβ.2

include p in
theorem reverse_left_le (h : a.NoCancellation b) :
    a.reverseSpace ≤ c.reverseSpace.comap (R.ad b.rep) := by
  rw [a.reverseSpace_eq_biSup]
  refine iSup₂_le fun α hα => (b.ad_rootSpace_le α).trans ?_
  exact Submodule.comap_mono (c.rootSpace_le_reverse (p.left_inversion h hα))

include p in
theorem reverse_right_le (h : a.NoCancellation b) : b.reverseSpace ≤ c.reverseSpace := by
  rw [b.reverseSpace_eq_biSup]
  exact iSup₂_le fun β hβ => c.rootSpace_le_reverse (p.right_inversion h hβ)

/-- The tangent map of multiplication in exponential coordinates. -/
def inversionAdd (h : a.NoCancellation b) : a.reverseSpace × b.reverseSpace →ₗ[ℝ] c.reverseSpace :=
  (((R.ad b.rep).comp a.reverseSpace.subtype).coprod b.reverseSpace.subtype).codRestrict
    c.reverseSpace fun x => c.reverseSpace.add_mem (p.reverse_left_le h x.1.property)
      (p.reverse_right_le h x.2.property)

theorem coe_inversionAdd (h : a.NoCancellation b) (x : a.reverseSpace × b.reverseSpace) :
    (p.inversionAdd h x : 𝔸) = R.ad b.rep x.1 + x.2 := rfl

theorem injective_inversionAdd (h : a.NoCancellation b) : Function.Injective (p.inversionAdd h) := by
  apply (LinearMap.ker_eq_bot).mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨X,Y⟩ he
  have hs : R.ad b.rep X + (Y : 𝔸) = 0 := congrArg Subtype.val he
  have hf : R.ad b.rep X ∈ b.forwardSpace := by
    refine ⟨(p.reverse_left_le h X.property : R.ad b.rep X ∈ c.reverseSpace).1, ?_⟩
    change R.ad b.rep⁻¹ (R.ad b.rep X) ∈ Q.nilradical
    rw [← R.ad_mul, inv_mul_cancel, R.ad_one]
    exact X.property.1
  have hr : R.ad b.rep X ∈ b.reverseSpace := by
    rw [eq_neg_of_add_eq_zero_left hs]
    exact b.reverseSpace.neg_mem Y.property
  have hx := Submodule.disjoint_def.mp b.disjoint_forward_reverse _ hf hr
  rw [hx, zero_add] at hs
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext hs)
  change (X : 𝔸) = 0
  rw [← R.ad_one X, ← inv_mul_cancel b.rep, R.ad_mul, hx, map_zero]

theorem surjective_inversionAdd (h : a.NoCancellation b) : Function.Surjective (p.inversionAdd h) := by
  let f := c.reverseSpace.subtype.comp (p.inversionAdd h)
  have hr : c.reverseSpace ≤ LinearMap.range f := by
    rw [c.reverseSpace_eq_biSup]
    refine iSup₂_le fun β hβ X hX => ?_
    rcases p.inversion_cases hβ with hl | hr
    · have hm : R.ad b.rep⁻¹ X ∈ a.reverseSpace :=
        a.rootSpace_le_reverse hl (b.inverseLift.ad_rootSpace_le β hX)
      refine ⟨(⟨_, hm⟩, 0), ?_⟩
      change R.ad b.rep (R.ad b.rep⁻¹ X) + 0 = X
      rw [add_zero, ← R.ad_mul, mul_inv_cancel, R.ad_one]
    · refine ⟨(0, ⟨_, b.rootSpace_le_reverse hr hX⟩), ?_⟩
      change R.ad b.rep 0 + X = X
      rw [map_zero, zero_add]
  intro X
  obtain ⟨x,hx⟩ := hr X.property
  exact ⟨x, Subtype.ext hx⟩

/-- Direct sum decomposition in the target Lie algebra, with the first
factor transported by the second representative. -/
def inversionSum (h : a.NoCancellation b) : (a.reverseSpace × b.reverseSpace) ≃L[ℝ] c.reverseSpace :=
  (LinearEquiv.ofBijective (p.inversionAdd h)
    ⟨p.injective_inversionAdd h, p.surjective_inversionAdd h⟩).toContinuousLinearEquiv

theorem coe_inversionSum (h : a.NoCancellation b) (x : a.reverseSpace × b.reverseSpace) :
    (p.inversionSum h x : 𝔸) = R.ad b.rep x.1 + x.2 := rfl

theorem inversionSum_split (h : a.NoCancellation b) (H : S.splitPart)
    (X : a.reverseSpace) (Y : b.reverseSpace) :
    p.inversionSum h (a.reverseSplitAd (b.split H) X, b.reverseSplitAd H Y) =
      c.reverseSplitAd H (p.inversionSum h (X,Y)) := by
  apply Subtype.ext
  rw [p.coe_inversionSum, c.coe_reverseSplitAd, p.coe_inversionSum]
  simp only [a.coe_reverseSplitAd, b.coe_reverseSplitAd, map_add]
  have he := b.conjA H
  rw [Q.coverA_id, S.coverA_id, ← Q.coe_splitPartExp, ← S.coe_splitPartExp] at he
  rw [← R.ad_mul, ← R.ad_mul, he, ← mul_assoc b.rep, mul_inv_cancel_left]

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
