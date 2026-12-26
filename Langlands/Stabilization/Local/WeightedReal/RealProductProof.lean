import Langlands.Stabilization.Local.WeightedReal.RealProduct
import Langlands.Stabilization.Local.WeightedReal.PrimeExtensionProof
import Langlands.Endoscopy.Weighted.TwistedWeightLimitProof
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.LinearAlgebra.GMFamilyFaceRestriction
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitIntegral

/-! # Passing Arthur's product formula to the origin -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted MeasureTheory
open Langlands.Stabilization.Local.Weighted
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a b : Submodule ℝ E} {Q : Finset E}
  {c d : Finset E → StrongDual ℝ a → ℂ}

namespace PrimeProduct

theorem family_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hc : IsFamily R a c) :
    Tendsto (cM R a c) (𝓝[weightRegular R a] 0) (𝓝 (familyZeroValue R a c)) := by
  have : (𝓝[weightRegular R a] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  obtain ⟨L, hL⟩ := exists_tendsto_cM hR ha hc
  rw [familyZeroValue, hL.limUnder_eq]
  exact hL

private theorem common_regular (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (X : Finset a) (hX : (0 : a) ∉ X) :
    ∃ U : Set (StrongDual ℝ a), Dense U ∧ ∀ Λ ∈ U,
      (∀ z ∈ X, Λ z ≠ 0) ∧ OffWalls R a Λ ∧ ∀ Q ∈ faces R a, Λ ∈ primeRegular R a Q := by
  obtain ⟨Z, hZ, hz⟩ := primeFaceExpansion R a d hR ha hd
  let Y := X ∪ Z ∪ (restrictedRoots a R).erase 0
  have hY : (0 : a) ∉ Y := by simp [Y, hX, hZ]
  let l : a → StrongDual ℝ a →L[ℝ] ℝ := fun z => ContinuousLinearMap.apply ℝ ℝ z
  have hl : ∀ z ∈ Y, l z ≠ 0 := by
    intro z hy he
    have hn : z ≠ 0 := fun h => hY (h ▸ hy)
    exact (real_inner_self_pos.mpr hn).ne' (DFunLike.congr_fun he (innerSL ℝ z))
  refine ⟨_, dense_nonzero_forms (V := StrongDual ℝ a) Y l hl, fun Λ hΛ => ?_⟩
  refine ⟨fun z hx => hΛ z (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
    fun α hα hn => hΛ _ (Finset.mem_union_right _ (Finset.mem_erase.mpr
      ⟨hn, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩)), fun Q hQ => ?_⟩
  exact (hz Λ (fun z h => hΛ z (Finset.mem_union_left _ (Finset.mem_union_right _ h))) Q hQ).1

private theorem split (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : IsFamily R a c) (hd : IsFamily R a d) :
    familyZeroValue R a (familyMul a c d) =
      ∑ Q ∈ faces R a,
        familyZeroValue (leviRoots R Q) a (fun S => c (Q ∪ S)) * comparisonPrime R a d Q := by
  obtain ⟨X, hX, hs⟩ := splittingFormula R a hR ha c d hc hd
  obtain ⟨U, hu, hr⟩ := common_regular hR ha hd X hX
  have : (𝓝[U] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hu 0)
  have huw : U ⊆ weightRegular R a := fun Λ hΛ P hp =>
    theta_ne_zero_of_offWalls hR ha (Finset.Subset.refl _) hp (hr Λ hΛ).2.1
  have ht := (family_limit hR ha (c := familyMul a c d) (isFamily_mul hc hd)).mono_left
    (nhdsWithin_mono 0 huw)
  have he : (cM R a (familyMul a c d)) =ᶠ[𝓝[U] 0]
      (fun Λ => ∑ Q ∈ faces R a, cQM R a c Q Λ * dPrime R a d Q Λ) := by
    refine eventually_nhdsWithin_of_forall fun Λ hΛ => ?_
    rw [hs Λ (hr Λ hΛ).1]
    exact Finset.sum_congr rfl fun Q _ =>
      congrArg (cQM R a c Q Λ * ·) (PrimeFace.prime_proj Λ (Finset.Subset.refl Q))
  refine tendsto_nhds_unique (ht.congr' he) (tendsto_finsetSum _ fun Q hQ => ?_)
  have hT := isRootSet_leviRoots hR hQ
  have hA := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have hU : U ⊆ weightRegular (leviRoots R Q) a := fun Λ hΛ P hp =>
    theta_ne_zero_of_offWalls hT hA (Finset.filter_subset _ _) hp (hr Λ hΛ).2.1
  have hV : U ⊆ primeRegular R a Q := fun Λ hΛ => (hr Λ hΛ).2.2 Q hQ
  exact ((family_limit hT hA (isFamily_union hR hQ hc)).mono_left (nhdsWithin_mono 0 hU)).mul
    ((primeExtension R a d hR ha hd Q hQ).2.2.2.mono_left (nhdsWithin_mono 0 hV))

private theorem constant_value (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hQ : Q ∈ faces R a) :
    familyZeroValue (leviRoots R Q) a (fun _ _ => 1) =
      if Q ∈ parabolics R a then 1 else 0 := by
  have hT := isRootSet_leviRoots hR hQ
  have hA := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  split_ifs with hp
  · have : (𝓝[weightRegular (leviRoots R Q) a] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hT hA 0)
    have he : cM (leviRoots R Q) a (fun _ _ => 1) = (fun _ => 1) :=
      funext fun Λ => cQM_parabolic hR hp (fun _ _ => 1) Λ
    rw [familyZeroValue, he]
    exact tendsto_const_nhds.limUnder_eq
  · have hle := centralSpace_le_of_isLeviSpace hA
    have hne : relativeSpace (leviRoots R Q) a ≠ ⊥ := by
      intro hz
      have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
      rw [inf_comm, ← relativeSpace, hz, sup_bot_eq] at h
      apply hp
      have hf : faceSpace R a Q = a := (inf_eq_right.mpr hle).trans h
      exact hf ▸ PrimeFace.chamber hR ha hQ
    have : Nontrivial (relativeSpace (leviRoots R Q) a) := Submodule.nontrivial_iff_ne_bot.mpr hne
    have : Nonempty (parabolics (leviRoots R Q) a) := by
      obtain ⟨q, hq⟩ := exists_isRegular (leviRoots R Q) a
      exact ⟨⟨_, mem_parabolics_iff.mpr ⟨q, hq, rfl⟩⟩⟩
    have h1 : (fun (_ : Finset E) (_ : StrongDual ℝ a) => (1 : ℂ)) =
        heightFamily a (fun _ => 0) := by
      funext S Λ
      simp [heightFamily]
    have hpos : IsPositiveOrthogonalSet (leviRoots R Q) a (-(fun _ => (0 : a))) :=
      fun _ _ _ _ _ _ => ⟨0, le_rfl, by simp⟩
    rw [h1, ← twistedWeight_eq_familyZeroValue, weightHull _ a hT hA _ hpos]
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    simp [projectedWeight, arthurWeight, Set.range_const, Measure.real]

theorem face_of_chamber (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hb : IsLeviSpace R b) (hle : b ≤ a) (hp : Q ∈ parabolics R b) :
    Q ∈ faces R a ∧ faceSpace R a Q = b := by
  obtain ⟨p, hr, rfl⟩ := mem_parabolics_iff.mp hp
  exact ⟨mem_faces_iff.mpr ⟨p, hle hr.1, rfl⟩,
    (faceSpace_posSet_eq hR ha (hle hr.1)).trans (leviSpaceOf_eq_of_isRegular hb hr)⟩

private theorem induced_value (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (hb : IsLeviSpace R b) (hle : b ≤ a) (hp : Q ∈ parabolics R b) :
    comparisonPrime R b (inducedFamily R b a d) Q = comparisonPrime R a d Q := by
  obtain ⟨hQ, hF⟩ := face_of_chamber hR ha hb hle hp
  obtain ⟨_, hn, _, ht⟩ := primeExtension R a d hR ha hd Q hQ
  have ht' := (primeExtension R b _ hR hb (isFamily_inducedFamily hR hle hd)
    Q (parabolics_subset_faces R b hp)).2.2.2
  have hr : Tendsto (restrictParam a b) (𝓝[primeRegular R a Q] 0) (𝓝[primeRegular R b Q] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall ?_⟩
    · have h := (contDiff_extendParam a b).continuous.tendsto (0 : StrongDual ℝ a)
      change Tendsto (extendParam a b) (𝓝[primeRegular R a Q] 0) (𝓝 0)
      simpa [extendParam] using h.mono_left
        (nhdsWithin_le_nhds (s := primeRegular R a Q))
    · intro Λ hΛ K hk
      rw [PrimeFace.subfaces hR ha hle hF.le] at hk
      have hk' := (faceSpace_mono (Finset.mem_filter.mp hk).2).trans hF.le
      rw [PrimeFace.nested hle hF.le, PrimeFace.nested hle hk',
        PrimeFace.restrict_nested hle hF.le, PrimeFace.restrict_nested hle hk']
      exact hΛ K hk
  refine tendsto_nhds_unique ((ht'.comp hr).congr' ?_) ht
  exact Eventually.of_forall (PrimeFace.induced_prime hR ha hd hle hF.le)

private theorem group_chambers (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) :
    familyZeroValue R a d = ∑ Q ∈ parabolics R a, comparisonPrime R a d Q := by
  have h1 : IsFamily R a (fun _ _ => 1) :=
    ⟨fun _ _ => contDiff_const, fun _ _ _ _ _ _ _ _ => rfl⟩
  have he := split hR ha h1 hd
  have hm : familyMul a (fun _ _ => 1) d = d := by ext; simp [familyMul]
  rw [hm] at he
  rw [he, ← Finset.sum_subset (parabolics_subset_faces R a)
    (f := fun Q => familyZeroValue (leviRoots R Q) a (fun _ _ => 1) * comparisonPrime R a d Q)]
  · refine Finset.sum_congr rfl fun Q hp => ?_
    rw [constant_value hR ha (parabolics_subset_faces R a hp), ite_eq_left hp, one_mul]
  · intro Q hQ hp
    rw [constant_value hR ha hQ, ite_eq_right hp, zero_mul]

end PrimeProduct

open PrimeProduct in
theorem realProduct (R : Finset E) (a : Submodule ℝ E)
    (c d : Finset E → StrongDual ℝ a → ℂ) : RealProductStatement R a c d := by
  intro hR ha hc hd
  refine ⟨PrimeProduct.split hR ha hc hd, fun b hb hle => ?_⟩
  rw [group_chambers hR hb (isFamily_inducedFamily hR hle hd)]
  exact Finset.sum_congr rfl fun Q hp => induced_value hR ha hd hb hle hp

end Langlands.Stabilization.Local.WeightedReal
