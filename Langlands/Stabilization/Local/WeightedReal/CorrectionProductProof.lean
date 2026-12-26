import Langlands.Stabilization.Local.WeightedReal.CorrectionProduct
import Langlands.Stabilization.Local.WeightedReal.RealProductProof
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Regrouping the spectral product of a root correction by Levi spaces -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted
open scoped ContDiff Topology RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a L : Submodule ℝ E} {Q S : Finset E}
  {ρ : a → a} {b : a → ℝ} {v : Finset E → StrongDual ℝ a → ℂ}

namespace RootProduct

private theorem disjoint (hR : IsRootSet R) (hQ : Q ∈ faces R a)
    (hS : S ∈ parabolics (leviRoots R Q) a) :
    Disjoint (restrictedRoots a Q) (restrictedRoots a S) := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  obtain ⟨s, _, rfl⟩ := mem_parabolics_iff.mp hS
  rw [leviRoots_posSet_eq_filter hR]
  refine Finset.disjoint_left.mpr fun δ hδ hδ' => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hδ
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hδ'
  have hyq := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  have heq := congrArg (fun z : a => ⟪(z : E), q⟫) he
  rw [inner_restrictedRoot hq, inner_restrictedRoot hq, hyq] at heq
  exact (Finset.mem_filter.mp hx).2.ne heq

private theorem factor (hR : IsRootSet R) (hQ : Q ∈ faces R a)
    (hS : S ∈ parabolics (leviRoots R Q) a) (ρ : a → a) (b : a → ℝ) (Λ : StrongDual ℝ a) :
    correctionFamily a ρ b (Q ∪ S) Λ = correctionFamily a ρ b Q Λ * correctionFamily a ρ b S Λ := by
  have he : restrictedRoots a (Q ∪ S) = restrictedRoots a Q ∪ restrictedRoots a S :=
    Finset.image_union _ _
  unfold correctionFamily
  rw [he, Finset.prod_union (disjoint hR hQ hS)]

private theorem smooth (ρ : a → a) (b : a → ℝ) (S : Finset E) :
    ContDiff ℝ ∞ (correctionFamily a ρ b S) := by
  unfold correctionFamily
  apply contDiff_prod
  intro α _
  unfold rootCorrection
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_id.clm_apply contDiff_const) :
      ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => (2 : ℝ)⁻¹ * Λ (ρ α)))

private theorem levi_family (hR : IsRootSet R) (hQ : Q ∈ faces R a)
    (hr : IsFamily R a (correctionFamily a ρ b)) :
    IsFamily (leviRoots R Q) a (correctionFamily a ρ b) := by
  refine ⟨fun S _ => smooth ρ b S, ?_⟩
  intro S hS T hT z hz Λ hΛ
  have he := (isFamily_union hR hQ hr).2 S hS T hT z hz Λ hΛ
  dsimp only at he
  rw [factor hR hQ hS, factor hR hQ hT] at he
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _) he

private theorem drop (hR : IsRootSet R) (ha : IsLeviSpace R a) (hv : IsFamily R a v)
    {u : Finset E → StrongDual ℝ a → ℂ} (ρ : a → a) (b : a → ℝ) (Q : Finset E)
    (he : ∀ S ∈ parabolics R a, ∀ Λ, u S Λ = correctionFamily a ρ b Q Λ * v S Λ) :
    familyZeroValue R a u = familyZeroValue R a v := by
  have : (𝓝[weightRegular R a] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  have ht := ((smooth ρ b Q).continuous.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := weightRegular R a))
  have h0 : correctionFamily a ρ b Q 0 = 1 := by simp [correctionFamily, rootCorrection]
  rw [h0] at ht
  have hl := ht.mul (PrimeProduct.family_limit hR ha hv)
  rw [one_mul] at hl
  refine Tendsto.limUnder_eq (hl.congr' (Eventually.of_forall fun Λ => ?_))
  rw [cM, cM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [he S hS Λ, mul_assoc]

theorem face_roots (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a) :
    (R.filter fun β => restrictedRoot (faceSpace R a Q) β = 0) = leviRoots R Q := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  rw [faceSpace_posSet_eq hR ha hq, leviRoots_posSet_eq_filter hR]
  refine Finset.filter_congr fun β hb => ⟨fun h => ?_,
    restrictedRoot_eq_zero_of_pairing_eq_zero rfl hb⟩
  exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mp h q (isRegular_leviSpaceOf q).1

private theorem fiber (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a) :
    (faces R a).filter (fun Q => faceSpace R a Q = L) = parabolics R L := by
  obtain ⟨hle, hflat⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  ext Q
  rw [Finset.mem_filter]
  refine ⟨fun ⟨hQ, he⟩ => ?_, PrimeProduct.face_of_chamber hR ha hflat hle⟩
  exact he ▸ PrimeFace.chamber hR ha hQ

private theorem expand (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hr : IsFamily R a (correctionFamily a ρ b)) (hv : IsFamily R a v) :
    familyZeroValue R a (familyMul a (correctionFamily a ρ b) v) =
      ∑ L ∈ leviSpaces R a, leviCorrection R a L (correctionFamily a ρ b) *
        familyZeroValue R L (inducedFamily R L a v) := by
  obtain ⟨hs, hg⟩ := realProduct R a _ _ hR ha hr hv
  have hm : ∀ Q ∈ faces R a, faceSpace R a Q ∈ leviSpaces R a :=
    fun Q hQ => Finset.mem_image.mpr ⟨Q, hQ, rfl⟩
  rw [hs, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨hle, hflat⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  rw [fiber hR ha hL, hg L hflat hle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q hp => ?_
  obtain ⟨hQ, hF⟩ := PrimeProduct.face_of_chamber hR ha hflat hle hp
  have he := face_roots hR ha hQ
  rw [hF] at he
  rw [leviCorrection, he]
  exact congrArg (· * comparisonPrime R a v Q) (drop (isRootSet_leviRoots hR hQ)
    (isLeviSpace_leviRoots_of_mem_faces hR ha hQ) (levi_family hR hQ hr) ρ b Q
    (fun _ hS => factor hR hQ hS ρ b))

end RootProduct

open RootProduct in
theorem correctionProduct (R : Finset E) (a : Submodule ℝ E) (ρ : a → a) (b : a → ℝ)
    (v : Finset E → StrongDual ℝ a → ℂ) : CorrectionProductStatement R a ρ b v := by
  intro hR ha hr hv
  refine ⟨expand hR ha hr hv, fun Q hQ => ?_⟩
  have hU := isRootSet_leviRoots hR hQ
  have hA := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have hu := levi_family hR hQ hr
  have hw := isFamily_union hR hQ hv
  refine ⟨hu, Eq.trans ?_ (expand hU hA hu hw)⟩
  refine RootProduct.drop hU hA (isFamily_mul hu hw) ρ b Q ?_
  intro S hS Λ
  change correctionFamily a ρ b (Q ∪ S) Λ * v (Q ∪ S) Λ =
    correctionFamily a ρ b Q Λ * (correctionFamily a ρ b S Λ * v (Q ∪ S) Λ)
  rw [factor hR hQ hS, mul_assoc]

end Langlands.Stabilization.Local.WeightedReal
