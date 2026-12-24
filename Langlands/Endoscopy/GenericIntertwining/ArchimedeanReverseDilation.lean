import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionDeterminant
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeProduct

/-! # The split action and exponential coordinates on the inversion space -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)

theorem ad_split_le_reverse (H : Q.splitPart) :
    w.reverseSpace ≤ w.reverseSpace.comap (R.ad (Q.splitPartExp H : G)) := by
  rw [w.reverseSpace_eq_biSup]
  refine iSup₂_le fun β hβ => ?_
  intro X hX
  change R.ad (Q.splitPartExp H : G) X ∈ (⨆ α ∈ w.inverseLift.inversions, Q.rootSpace α)
  rw [Q.ad_splitPartExp_of_mem_rootSpace H hX]
  exact (le_biSup Q.rootSpace hβ : Q.rootSpace β ≤ ⨆ α ∈ w.inverseLift.inversions,
    Q.rootSpace α) ((Q.rootSpace β).smul_mem _ hX)

private def reverseEnd (H : Q.splitPart) : Module.End ℝ w.reverseSpace :=
  (R.ad (Q.splitPartExp H : G)).restrict (w.ad_split_le_reverse H)

private theorem reverseEnd_neg (H : Q.splitPart) (X : w.reverseSpace) :
    w.reverseEnd (-H) (w.reverseEnd H X) = X := by
  apply Subtype.ext
  change R.ad (Q.splitPartExp (-H) : G) (R.ad (Q.splitPartExp H : G) X) = _
  rw [← R.ad_mul, ← Subgroup.coe_mul, ← Q.splitPartExp_add, neg_add_cancel,
    Q.splitPartExp_zero, Subgroup.coe_one, R.ad_one]

/-- Adjoint action of the target split torus on the inversion space. -/
def reverseSplitAd (H : Q.splitPart) : w.reverseSpace ≃L[ℝ] w.reverseSpace :=
  (LinearEquiv.ofLinearMap (w.reverseEnd H) (w.reverseEnd (-H))
    (LinearMap.ext fun X => by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, neg_neg] using w.reverseEnd_neg (-H) X)
    (LinearMap.ext (w.reverseEnd_neg H))).toContinuousLinearEquiv

theorem coe_reverseSplitAd (H : Q.splitPart) (X : w.reverseSpace) :
    (w.reverseSplitAd H X : 𝔸) = R.ad (Q.splitPartExp H : G) X := rfl

/-- Inclusion into the full target nilradical. -/
def reverseInclusion : w.reverseSpace →L[ℝ] Q.nilradical :=
  (Submodule.inclusion (show w.reverseSpace ≤ Q.nilradical from inf_le_left)).toContinuousLinearMap

theorem reverseInclusion_ad (H : Q.splitPart) (X : w.reverseSpace) :
    w.reverseInclusion (w.reverseSplitAd H X) =
    Q.nilradicalLeviAd (Q.splitPartExp H) (w.reverseInclusion X) := by
  apply Subtype.ext
  rw [Q.coe_nilradicalLeviAd, unitConjugation_apply, ← R.ad_apply]
  rfl

theorem tendsto_reverseSplitAd (X : w.reverseSpace) :
    Tendsto (fun t : ℝ => w.reverseSplitAd (t • -Q.regularElement) X) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ =>
      Q.nilradicalLeviAd (Q.splitPartExp (t • -Q.regularElement)) (w.reverseInclusion X))
      atTop (𝓝 0) := by
    rw [Q.nilradicalExpHomeomorph.isEmbedding.tendsto_nhds_iff,
      Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    simp only [Function.comp_def, Q.nilradicalExpHomeomorph_nilradicalLeviAd,
      Q.nilradicalExpHomeomorph_zero, Subgroup.coe_one, Q.coe_nilradicalLeviConj]
    exact Q.tendsto_splitFlow_neg_regular (Q.nilradicalExpHomeomorph (w.reverseInclusion X)).property
  simp_rw [← w.reverseInclusion_ad] at ht
  rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff] at ht ⊢
  exact ht

theorem log_mem_reverse {X : Q.nilradical}
    (h : w.rep⁻¹ * (Q.nilradicalExpHomeomorph X : G) * w.rep ∈ P.coverNbar (MonoidHom.id G)) :
    (X : 𝔸) ∈ w.reverseSpace := by
  classical
  have ht := w.inverseLift.tendsto_splitFlow_conj P.regularElement
    (P.tendsto_splitFlow_regular_iff.mpr h)
  simp only [inverseLift, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at ht
  have hs := (Q.tendsto_splitFlow_exp_iff _ X).mp ht
  rw [w.reverseSpace_eq_biSup, ← Q.nilradicalRootBasis.linearCombination_repr X,
    Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hβ : i.1.val ∈ w.inverseLift.inversions :=
    ⟨i.1.property, hs i (Finsupp.mem_support_iff.mp hi)⟩
  rw [Submodule.coe_smul]
  exact (le_biSup Q.rootSpace hβ : Q.rootSpace i.1.val ≤ ⨆ α ∈ w.inverseLift.inversions,
    Q.rootSpace α) ((Q.rootSpace i.1.val).smul_mem _ (Q.nilradicalRootBasis_mem i))

theorem exp_mem_reverse (X : w.reverseSpace) :
    w.rep⁻¹ * (Q.nilradicalExpHomeomorph (w.reverseInclusion X) : G) * w.rep ∈
      P.coverNbar (MonoidHom.id G) := by
  have hq : Q.nilradical ≤ R.lieAlgebra := by
    rw [Q.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  let Y : R.lieAlgebra := ⟨X, hq X.property.1⟩
  have hm : ((R.adjoint w.rep⁻¹ Y : R.lieAlgebra) : 𝔸) ∈ P.oppositePair.nilradical := by
    rw [P.nilradical_oppositePair, R.coe_adjoint_apply, ← R.ad_apply]
    exact X.property.2
  have h := P.oppositePair.exp_mem_nilradicalSubgroup hm
  rw [R.exp_adjoint_apply, inv_inv] at h
  rw [P.coverNbar_id]
  exact h

private def reverseExp (X : w.reverseSpace) : w.complement :=
  ⟨⟨Q.nilradicalExpHomeomorph (w.reverseInclusion X), Q.coverN_id.ge
    (Q.nilradicalExpHomeomorph (w.reverseInclusion X)).property⟩,
    (w.mem_complement _).mpr (w.exp_mem_reverse X)⟩

private def reverseLog (n : w.complement) : w.reverseSpace :=
  let m : Q.nilradicalSubgroup := ⟨n.val, Q.coverN_id.le n.val.property⟩
  ⟨Q.nilradicalExpHomeomorph.symm m, w.log_mem_reverse (by
    rw [Homeomorph.apply_symm_apply]; exact (w.mem_complement n.val).mp n.property)⟩

/-- The nilradical exponential restricted to the inversion subgroup. -/
def reverseExpHomeomorph : w.reverseSpace ≃ₜ w.complement where
  toFun := w.reverseExp
  invFun := w.reverseLog
  left_inv X := by
    apply Subtype.ext
    change (Q.nilradicalExpHomeomorph.symm
      (Q.nilradicalExpHomeomorph (w.reverseInclusion X)) : 𝔸) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  right_inv n := by
    let m : Q.nilradicalSubgroup := ⟨n.val, Q.coverN_id.le n.val.property⟩
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : Q.nilradicalSubgroup => (u : G))
      (Q.nilradicalExpHomeomorph.apply_symm_apply m)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (Q.nilradicalExpHomeomorph.continuous.comp
      w.reverseInclusion.continuous)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (Q.nilradicalExpHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun n : w.complement => Q.coverN_id.le n.val.property)))

theorem coe_reverseExpHomeomorph (X : w.reverseSpace) :
    ((w.reverseExpHomeomorph X).val : G) =
      (Q.nilradicalExpHomeomorph (w.reverseInclusion X) : G) := rfl

theorem toUnits_reverseExpHomeomorph (X : w.reverseSpace) :
    R.toUnits ((w.reverseExpHomeomorph X).val : G) = expUnit 𝔸 (X : 𝔸) :=
  Q.toUnits_nilradicalExpHomeomorph (w.reverseInclusion X)

theorem reverseExpHomeomorph_ad (H : Q.splitPart) (X : w.reverseSpace) :
    ((w.reverseExpHomeomorph (w.reverseSplitAd H X)).val : G) = (Q.splitPartExp H : G) *
      ((w.reverseExpHomeomorph X).val : G) * (Q.splitPartExp H : G)⁻¹ := by
  rw [w.coe_reverseExpHomeomorph, w.coe_reverseExpHomeomorph, w.reverseInclusion_ad,
    Q.nilradicalExpHomeomorph_nilradicalLeviAd, Q.coe_nilradicalLeviConj]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
