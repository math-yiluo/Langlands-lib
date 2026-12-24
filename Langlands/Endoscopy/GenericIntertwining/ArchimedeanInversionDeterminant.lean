import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCarrying

/-! # The split determinant on the inversion space -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Module
open private rootSpace_transport from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives
open private ambientAdjoint from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
open private finrank_rootSpace_neg from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRayConjugation

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)

/-- Inverse transport with the sign chosen to preserve positivity. -/
def signedPull (β : Dual ℝ Q.splitPart) : Dual ℝ P.splitPart :=
  if β (w.split.symm P.regularElement) < 0 then -w.split.symm.dualMap β
  else w.split.symm.dualMap β

theorem signedPull_positive {β : Dual ℝ Q.splitPart} (hβ : β ∈ Q.positiveRoots) :
    w.signedPull β ∈ P.positiveRoots := by
  have hr := w.isRoot_split hβ.1
  unfold signedPull
  split
  · next h => exact ⟨P.isRoot_neg hr, neg_pos.mpr h⟩
  · next h => exact ⟨hr, lt_of_le_of_ne (not_lt.mp h) (P.isRoot_apply_regularElement_ne_zero hr).symm⟩

theorem signedPull_inverse {β : Dual ℝ Q.splitPart} (hβ : β ∈ Q.positiveRoots) :
    w.inverseLift.signedPull (w.signedPull β) = β := by
  have he : w.split.dualMap (w.split.symm.dualMap β) = β := by
    ext X
    change β (w.split.symm (w.split X)) = _
    rw [LinearEquiv.symm_apply_apply]
  have h : w.split.symm.dualMap β (w.split Q.regularElement) = β Q.regularElement :=
    LinearMap.congr_fun he _
  unfold signedPull
  rw [show w.inverseLift.split.symm = w.split from rfl]
  split_ifs with h₁ h₂ h₃
  all_goals simp only [LinearMap.neg_apply, h, map_neg, he, neg_neg] at *
  all_goals linarith [hβ.2]

private theorem rho_signed (H : Q.splitPart) :
    P.rho (w.split H) = (1 / 2 : ℝ) *
      ∑ β ∈ Q.positiveRoots_finite.toFinset,
        if β (w.split.symm P.regularElement) < 0 then
          -((finrank ℝ (Q.rootSpace β) : ℝ) * β H)
        else (finrank ℝ (Q.rootSpace β) : ℝ) * β H := by
  rw [P.rho_apply]
  congr 1
  symm
  refine Finset.sum_bij (fun β _ => w.signedPull β) ?_ ?_ ?_ ?_
  · exact fun _ h => P.positiveRoots_finite.mem_toFinset.mpr
      (w.signedPull_positive (Q.positiveRoots_finite.mem_toFinset.mp h))
  · intro α hα β hβ he
    have h := congrArg w.inverseLift.signedPull he
    rwa [w.signedPull_inverse (Q.positiveRoots_finite.mem_toFinset.mp hα),
      w.signedPull_inverse (Q.positiveRoots_finite.mem_toFinset.mp hβ)] at h
  · intro α hα
    have h := P.positiveRoots_finite.mem_toFinset.mp hα
    exact ⟨_, Q.positiveRoots_finite.mem_toFinset.mpr (w.inverseLift.signedPull_positive h),
      w.inverseLift.signedPull_inverse h⟩
  · intro β _
    have hd := ((ambientAdjoint R w.rep⁻¹).ofSubmodules _ _ (rootSpace_transport w β)).finrank_eq
    have hv : w.split.symm.dualMap β (w.split H) = β H := by
      change β (w.split.symm (w.split H)) = _
      rw [LinearEquiv.symm_apply_apply]
    have hdim : finrank ℝ (P.rootSpace (w.signedPull β)) = finrank ℝ (Q.rootSpace β) := by
      rw [hd]
      unfold signedPull
      by_cases h : β (w.split.symm P.regularElement) < 0
      · rw [ite_eq_left h, finrank_rootSpace_neg]
      · rw [ite_eq_right h]
    rw [hdim]
    unfold signedPull
    split
    · rw [LinearMap.neg_apply, hv, mul_neg]
    · rw [hv]

/-- The difference of the two half sums counts each reversed root once. -/
theorem rho_sub_eq_sum_inversions (H : Q.splitPart) :
    Q.rho H - P.rho (w.split H) = ∑ β ∈ w.inverseLift.inversions_finite.toFinset,
      (finrank ℝ (Q.rootSpace β) : ℝ) * β H := by
  classical
  have he : w.inverseLift.inversions_finite.toFinset =
      Q.positiveRoots_finite.toFinset.filter (fun β => β (w.split.symm P.regularElement) < 0) := by
    ext β
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    rfl
  rw [he, Finset.sum_filter, Q.rho_apply, w.rho_signed, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split <;> ring

theorem reverseSpace_eq_biSup :
    w.reverseSpace = ⨆ β ∈ w.inverseLift.inversions, Q.rootSpace β := by
  let V := ⨆ β ∈ w.inverseLift.inversions, Q.rootSpace β
  have hm (β : Dual ℝ Q.splitPart) :
      Q.rootSpace β ≤ (P.rootSpace (w.split.symm.dualMap β)).comap (R.ad w.rep⁻¹) :=
    Submodule.map_le_iff_le_comap.mp (rootSpace_transport w β).le
  have hv : V ≤ w.reverseSpace := by
    refine iSup₂_le fun β hβ => le_inf (Q.rootSpace_le_nilradical hβ.1) ?_
    apply (hm β).trans
    apply Submodule.comap_mono
    exact le_biSup P.rootSpace
      (show w.split.symm.dualMap β ∈ P.negativeRoots from ⟨w.isRoot_split hβ.1.1, hβ.2⟩)
  have hq : Q.nilradical ≤ w.forwardSpace ⊔ V := by
    refine iSup₂_le fun β hβ => ?_
    have hr := w.isRoot_split hβ.1
    rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hr) with hn | hp
    · exact le_sup_of_le_right (le_biSup Q.rootSpace
        (show β ∈ w.inverseLift.inversions from ⟨hβ, hn⟩))
    · exact le_sup_of_le_left (le_inf (Q.rootSpace_le_nilradical hβ)
        ((hm β).trans (Submodule.comap_mono (P.rootSpace_le_nilradical ⟨hr, hp⟩))))
  refine le_antisymm ?_ hv
  intro X hX
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp (hq hX.1)
  have hy : Y ∈ w.reverseSpace := by
    simpa only [add_sub_cancel_right] using w.reverseSpace.sub_mem hX (hv hZ)
  rw [Submodule.disjoint_def.mp w.disjoint_forward_reverse Y hY hy, zero_add]
  exact hZ

private theorem det_on_roots (S : Set (Dual ℝ Q.splitPart)) (hS : S.Finite)
    (H : Q.splitPart) (V : Submodule ℝ 𝔸) (hV : V = ⨆ β ∈ S, Q.rootSpace β)
    (T : Module.End ℝ V)
    (hT : ∀ X : V, (T X : 𝔸) = R.ad (Q.splitPartExp H : G) X) :
    T.det = Real.exp (∑ β ∈ hS.toFinset, (finrank ℝ (Q.rootSpace β) : ℝ) * β H) := by
  classical
  subst V
  let _ : Fintype S := hS.fintype
  have hind : iSupIndep fun β : S => Q.rootSpace β :=
    Q.iSupIndep_rootSpace.comp Subtype.val_injective
  have hint := DirectSum.isInternal_biSup_submodule_of_iSupIndep (A := Q.rootSpace) S hind
  let v := fun i : S =>
    Module.finBasis ℝ ((Q.rootSpace i).comap (⨆ i ∈ S, Q.rootSpace i).subtype)
  let b := hint.collectedBasis v
  have hact : ∀ x, T (b x) = Real.exp ((x.1 : Dual ℝ Q.splitPart) H) • b x := by
    intro x
    exact Subtype.ext (by
      rw [hT, Submodule.coe_smul]
      exact Q.ad_splitPartExp_of_mem_rootSpace H (hint.collectedBasis_mem v x))
  have hdiag : LinearMap.toMatrix b b T =
      Matrix.diagonal fun x => Real.exp ((x.1 : Dual ℝ Q.splitPart) H) := by
    ext x y
    rw [LinearMap.toMatrix_apply, hact, map_smul, b.repr_self, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst y; simp
    · simp [hxy]
  rw [← LinearMap.det_toMatrix b, hdiag, Matrix.det_diagonal, Fintype.prod_sigma]
  have hdim : ∀ i : S,
      finrank ℝ ((Q.rootSpace i).comap (⨆ i ∈ S, Q.rootSpace i).subtype) =
        finrank ℝ (Q.rootSpace i) := fun i =>
    (Submodule.comapSubtypeEquivOfLe (le_biSup Q.rootSpace i.2)).finrank_eq
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdim,
    ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  exact (Finset.sum_subtype _ (fun _ => hS.mem_toFinset)
    (fun β => (finrank ℝ (Q.rootSpace β) : ℝ) * β H)).symm

theorem det_reverseSpace (H : Q.splitPart) (T : Module.End ℝ w.reverseSpace)
    (hT : ∀ X : w.reverseSpace, (T X : 𝔸) = R.ad (Q.splitPartExp H : G) X) :
    T.det = Real.exp (Q.rho H - P.rho (w.split H)) := by
  rw [w.rho_sub_eq_sum_inversions]
  exact det_on_roots _ w.inverseLift.inversions_finite H _ w.reverseSpace_eq_biSup T hT

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
