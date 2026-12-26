import Langlands.Stabilization.Local.WeightedReal.PrimeExtension
import Langlands.Stabilization.Local.WeightedReal.PrimeFaceWeightProof
import Langlands.Stabilization.Local.WeightedReal.PrimeFaceExpansionProof
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement

/-! # Smooth division for the prime expansion -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted
open scoped ContDiff Topology RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a b : Submodule ℝ E} {P Q K : Finset E}
  {d : Finset E → StrongDual ℝ a → ℂ}

namespace PrimeSmooth

private abbrev incident (R : Finset E) (a : Submodule ℝ E) (P : Finset E) :=
  (faces R a).filter (· ⊆ P)

private def Extends (R : Finset E) (a : Submodule ℝ E)
    (d : Finset E → StrongDual ℝ a → ℂ) (Q : Finset E) : Prop :=
  ∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧ Set.EqOn (dPrime R a d Q) g (primeRegular R a Q)

private def Regular (R : Finset E) (a : Submodule ℝ E)
    (d : Finset E → StrongDual ℝ a → ℂ) : Set (StrongDual ℝ a) :=
  {Λ | ∀ Q ∈ faces R a,
    let b := faceSpace R a Q
    let μ := restrictParam a b Λ
    Λ ∈ primeRegular R a Q ∧
    (∀ K ∈ incident R a Q, theta b (Q ∩ leviRoots R K) μ ≠ 0) ∧
    famRestrict R a d Q Λ = ∑ K ∈ incident R a Q,
      theta b Q μ * (theta b (Q ∩ leviRoots R K) μ)⁻¹ * dPrime R a d K Λ}

private theorem regular_dense (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) : Dense (Regular R a d) := by
  obtain ⟨Z, hZ, h⟩ := primeFaceExpansion R a d hR ha hd
  let l : a → StrongDual ℝ a →L[ℝ] ℝ := fun z => ContinuousLinearMap.apply ℝ ℝ z
  have hl : ∀ z ∈ Z, l z ≠ 0 := by
    intro z hz he
    have hn : z ≠ 0 := fun h => hZ (h ▸ hz)
    exact (real_inner_self_pos.mpr hn).ne' (DFunLike.congr_fun he (innerSL ℝ z))
  refine (dense_nonzero_forms (V := StrongDual ℝ a) Z l hl).mono ?_
  intro Λ hΛ
  exact h Λ hΛ

private theorem smooth_proj (a b : Submodule ℝ E) : ContDiff ℝ ∞ (paramProj a b) :=
  (contDiff_extendParam b a).comp (contDiff_extendParam a b)

private theorem smooth_restrict (hd : IsFamily R a d) (Q : Finset E) :
    ContDiff ℝ ∞ (famRestrict R a d Q) := by
  unfold famRestrict
  by_cases h : ∃ P ∈ parabolics R a, Q ⊆ P
  · simp only [dite_eq_left h]
    exact (hd.1 _ h.choose_spec.1).comp (smooth_proj _ _)
  · simp only [dite_eq_right h]
    exact contDiff_const

private theorem continuous_theta (a b : Submodule ℝ E) {ι : Type*} [Fintype ι] (v : ι → b) :
    Continuous fun μ => thetaOf b v (restrictParam a b μ) := by
  have hs : ContDiff ℝ ∞ (thetaOf b v) := by
    unfold thetaOf
    apply ContDiff.mul contDiff_const
    refine contDiff_prod fun i _ => ?_
    exact contDiff_imaginaryFactor (V := StrongDual ℝ b) (ContinuousLinearMap.apply ℝ ℝ (v i))
  exact hs.continuous.comp (contDiff_extendParam _ _).continuous

private theorem continuous_hat (a b : Submodule ℝ E) (S : Finset E) :
    Continuous fun μ => thetaHat S (restrictParam a b μ) := by
  simp only [thetaHat_eq_thetaOf_gramDual]
  exact continuous_theta a b (gramDual fun i : simpleRoots b S => (i : b))

set_option maxHeartbeats 600000 in
private theorem continuous_prime (hd : IsFamily R a d)
    {Λ : StrongDual ℝ a} (hΛ : Λ ∈ primeRegular R a Q) : ContinuousAt (dPrime R a d Q) Λ := by
  unfold dPrime
  refine tendsto_finsetSum _ fun K hk => ?_
  have hhat := continuous_hat a (faceSpace R a Q) (Q ∩ leviRoots R K)
  have ht : Continuous fun μ => theta (faceSpace R a K) K (restrictParam a (faceSpace R a K) μ) :=
    continuous_theta a _ (fun i : simpleRoots (faceSpace R a K) K => i.val)
  apply Tendsto.mul
  · apply Tendsto.mul
    · exact tendsto_const_nhds.mul (smooth_restrict hd K).continuous.continuousAt.tendsto
    · exact (hhat.continuousAt.inv₀ (hΛ K hk).1).tendsto
  · exact (ht.continuousAt.inv₀ (hΛ K hk).2).tendsto

private theorem on_wall (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ faces R a) (h : Q ⊆ P) (i : simpleRoots a P) (hi : faceIndices a P Q = {i})
    (Λ : StrongDual ℝ a) (hz : Λ i = 0) : paramProj a (faceSpace R a Q) Λ = Λ := by
  let U := chamberSpan (faceIndices a P Q)
  have hsub : U ≤ ℝ ∙ ((i : a) : E) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have he : j.val = i := Finset.mem_singleton.mp (hi ▸ j.prop)
    change ((j.val : a) : E) ∈ ℝ ∙ ((i : a) : E)
    rw [he]
    exact Submodule.mem_span_singleton_self _
  ext v
  rw [paramProj_apply_inclusion (faceSpace_le Q)]
  have he : (faceSpace R a Q).starProjection (v : E) = (v : E) - U.starProjection v := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · rw [faceSpace_eq_chamberSpan_orthogonal hR hP hQ h]
      exact ⟨a.sub_mem v.prop (chamberSpan_le _ (U.starProjection_apply_mem _)),
        U.sub_starProjection_mem_orthogonal _⟩
    · rw [sub_sub_cancel, faceSpace_eq_chamberSpan_orthogonal hR hP hQ h]
      exact Submodule.orthogonal_le inf_le_right
        (U.le_orthogonal_orthogonal (U.starProjection_apply_mem _))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hsub (U.starProjection_apply_mem v))
  have he' : Submodule.inclusion (faceSpace_le (R := R) (a := a) Q)
      (restrictedRoot (faceSpace R a Q) (v : E)) = v - r • (i : a) := by
    apply Subtype.ext
    rw [← hr] at he
    exact he
  rw [he', map_sub, map_smul, hz, smul_zero, sub_zero]

private theorem divide (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    {N : StrongDual ℝ a → ℂ} (hn : ContDiff ℝ ∞ N)
    (hz : ∀ i : simpleRoots a P, ∀ Λ : StrongDual ℝ a, Λ i = 0 → N Λ = 0) :
    ∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧ ∀ Λ, N Λ = theta a P Λ * g Λ := by
  let v : simpleRoots a P → a := Subtype.val
  let l : simpleRoots a P → StrongDual ℝ a →L[ℝ] ℝ := fun i => ContinuousLinearMap.apply ℝ ℝ (v i)
  have hi : LinearIndependent ℝ v := simpleRoots_independent hR ha hP
  have hl : ∀ i ∈ Finset.univ, l i ≠ 0 := by
    intro i _ he
    exact (real_inner_self_pos.mpr (hi.ne_zero i)).ne' (DFunLike.congr_fun he (innerSL ℝ (v i)))
  have hs : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j →
      ∃ Λ : StrongDual ℝ a, l i Λ = 0 ∧ l j Λ ≠ 0 := by
    intro i _ j _ hij
    refine ⟨innerSL ℝ (gramDual v j), inner_gramDual_ne v hi hij.symm, ?_⟩
    exact (inner_gramDual_self v hi j).trans_ne one_ne_zero
  obtain ⟨g, hg, he⟩ := smooth_factor_hyperplanes (V := StrongDual ℝ a) Finset.univ l hl hs hn
    (fun i _ => hz i)
  let c := (gramVolume v : ℂ)
  refine ⟨fun Λ => c * g Λ, contDiff_const.mul hg, fun Λ => ?_⟩
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr ((gramVolume_pos_iff _).mpr hi).ne'
  rw [he]
  let p := ∏ i, imaginaryFactor (l i) Λ
  change p * g Λ = c⁻¹ * p * (c * g Λ)
  field_simp

private abbrev proper (R : Finset E) (a : Submodule ℝ E) (P : Finset E) :=
  (incident R a P).erase P

private structure Frame (R : Finset E) (a : Submodule ℝ E)
    (d : Finset E → StrongDual ℝ a → ℂ) (P : Finset E) where
  roots : IsRootSet R
  flat : IsLeviSpace R a
  family : IsFamily R a d
  chamber : P ∈ parabolics R a
  W : Finset E → StrongDual ℝ a → ℂ
  D : Finset E → StrongDual ℝ a → ℂ
  smoothW : ∀ K ∈ incident R a P, ContDiff ℝ ∞ (W K)
  diagonal : W P = theta a P
  vanish : ∀ K ∈ incident R a P, ∀ i : simpleRoots a P, i ∉ faceIndices a P K →
    ∀ Λ : StrongDual ℝ a, Λ i = 0 → W K Λ = 0
  restrict : ∀ K ∈ incident R a P, ∀ Q ∈ faces R a, K ⊆ Q → Q ⊆ P → ∀ Λ : StrongDual ℝ a,
    let b := faceSpace R a Q
    let μ := restrictParam a b Λ
    theta b Q μ = theta b (Q ∩ leviRoots R K) μ * W K (paramProj a b Λ)
  smoothD : ∀ K ∈ proper R a P, ContDiff ℝ ∞ (D K)
  agrees : ∀ K ∈ proper R a P, Set.EqOn (dPrime R a d K) (D K) (primeRegular R a K)

private theorem exists_frame (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (hP : P ∈ parabolics R a)
    (ih : ∀ K ⊂ P, K ∈ faces R a → Extends R a d K) : Nonempty (Frame R a d P) := by
  have hw := primeFaceWeight R a hR ha P hP
  choose! W hs he _ hv hr using hw
  have he' (K) (hk : K ∈ proper R a P) : ∃ g : StrongDual ℝ a → ℂ,
      ContDiff ℝ ∞ g ∧ Set.EqOn (dPrime R a d K) g (primeRegular R a K) := by
    obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
    exact ih K (lt_of_le_of_ne h hne) hk
  choose! D hd' hagree using he'
  exact ⟨⟨hR, ha, hd, hP, W, D,
    fun K h => hs K (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2,
    he P (parabolics_subset_faces R a hP) (Finset.Subset.refl P) rfl,
    fun K h => hv K (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2,
    fun K h => hr K (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2,
    hd', hagree⟩⟩

namespace Frame

variable (F : Frame R a d P)

private def terms (Λ : StrongDual ℝ a) : ℂ :=
  ∑ K ∈ proper R a P, F.W K Λ * F.D K Λ

private theorem smooth_terms : ContDiff ℝ ∞ F.terms := by
  unfold terms
  exact ContDiff.sum fun K hk =>
    (F.smoothW K (Finset.mem_of_mem_erase hk)).mul (F.smoothD K hk)

private theorem generic_sum (hQ : Q ∈ faces R a) (hQP : Q ⊆ P)
    {Λ : StrongDual ℝ a} (hΛ : Λ ∈ Regular R a d) :
    famRestrict R a d Q Λ = ∑ K ∈ incident R a Q,
      F.W K (paramProj a (faceSpace R a Q) Λ) * dPrime R a d K Λ := by
  have h := hΛ Q hQ
  rw [h.2.2]
  refine Finset.sum_congr rfl fun K hk => ?_
  obtain ⟨hk', hKQ⟩ := Finset.mem_filter.mp hk
  have he := F.restrict K (Finset.mem_filter.mpr ⟨hk', hKQ.trans hQP⟩) Q hQ hKQ hQP Λ
  have hn := h.2.1 K hk
  dsimp only at he
  rw [he, mul_right_comm _ (F.W K _), mul_inv_cancel₀ hn, one_mul]

omit [FiniteDimensional ℝ E] in
private theorem proper_subset (hQP : Q ⊂ P) :
    incident R a Q ⊆ proper R a P := by
  intro K hk
  obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_erase.mpr ⟨fun he => hQP.2 (he ▸ h),
    Finset.mem_filter.mpr ⟨hk, h.trans hQP.1⟩⟩

private theorem proper_sum (hQ : Q ∈ faces R a) (hQP : Q ⊂ P) (Λ : StrongDual ℝ a) :
    famRestrict R a d Q Λ = ∑ K ∈ incident R a Q,
      F.W K (paramProj a (faceSpace R a Q) Λ) * F.D K Λ := by
  have hs : Continuous fun μ => ∑ K ∈ incident R a Q,
      F.W K (paramProj a (faceSpace R a Q) μ) * F.D K μ := by
    refine continuous_finsetSum _ fun K hk => ?_
    have hp := proper_subset hQP hk
    exact ((F.smoothW K (Finset.mem_of_mem_erase hp)).continuous.comp
      (smooth_proj _ _).continuous).mul (F.smoothD K hp).continuous
  refine eq_of_continuousAt_of_dense (regular_dense F.roots F.flat F.family) ?_
    (smooth_restrict F.family Q).continuous.continuousAt hs.continuousAt
  intro μ hμ
  rw [F.generic_sum hQ hQP.1 hμ]
  refine Finset.sum_congr rfl fun K hk => ?_
  rw [F.agrees K (proper_subset hQP hk) (hμ K (Finset.mem_filter.mp hk).1).1]

private theorem residual (Λ : StrongDual ℝ a) (hΛ : Λ ∈ Regular R a d) :
    d P Λ - F.terms Λ = theta a P Λ * dPrime R a d P Λ := by
  have hp := parabolics_subset_faces R a F.chamber
  have he := F.generic_sum hp (Finset.Subset.refl P) hΛ
  have hm : P ∈ incident R a P := Finset.mem_filter.mpr ⟨hp, Finset.Subset.refl P⟩
  rw [famRestrict_parabolic F.roots F.chamber, faceSpace_parabolic F.roots F.chamber,
    paramProj_self, ← Finset.add_sum_erase _ _ hm, F.diagonal] at he
  rw [he, add_sub_assoc, add_eq_left, sub_eq_zero]
  unfold terms
  refine Finset.sum_congr rfl fun K hk => ?_
  rw [F.agrees K hk (hΛ K (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).1).1]

private theorem wall_terms (i : simpleRoots a P) (Λ : StrongDual ℝ a) (hz : Λ i = 0) :
    d P Λ = F.terms Λ := by
  obtain ⟨Q, hQ, hQP, hi⟩ := exists_faceIndices F.roots F.flat F.chamber {i}
  have hne : Q ≠ P := by
    rintro rfl
    simp at hi
  have hlt : Q ⊂ P := lt_of_le_of_ne hQP hne
  have hp := on_wall F.roots F.chamber hQ hQP i hi Λ hz
  have he := F.proper_sum hQ hlt Λ
  rw [PrimeFace.restrict_eq F.roots F.flat F.family hQ F.chamber hQP, hp] at he
  refine he.trans (Finset.sum_subset (proper_subset hlt) ?_)
  intro K hk hn
  have hk' := Finset.mem_of_mem_erase hk
  obtain ⟨hkF, hkP⟩ := Finset.mem_filter.mp hk'
  have hni : i ∉ faceIndices a P K := by
    intro him
    have hsub : faceIndices a P Q ⊆ faceIndices a P K := by
      rwa [hi, Finset.singleton_subset_iff]
    exact hn (Finset.mem_filter.mpr ⟨hkF,
      (faceIndices_subset_iff F.roots F.chamber hQ hkF hQP hkP).mp hsub⟩)
  rw [F.vanish K hk' i hni Λ hz, zero_mul]

include F in
private theorem chamber_extension : Extends R a d P := by
  obtain ⟨g, hg, he⟩ := divide F.roots F.flat F.chamber
    ((F.family.1 P F.chamber).sub F.smooth_terms)
    (fun i Λ hz => sub_eq_zero.mpr (F.wall_terms i Λ hz))
  refine ⟨g, hg, fun Λ hΛ => eq_of_continuousAt_of_dense
    (regular_dense F.roots F.flat F.family) ?_ (continuous_prime F.family hΛ)
    hg.continuous.continuousAt⟩
  intro μ hμ
  have hp := parabolics_subset_faces R a F.chamber
  have hn := ((hμ P hp).1 P (Finset.mem_filter.mpr ⟨hp, Finset.Subset.refl P⟩)).2
  have hr : restrictParam a a μ = μ := by
    ext v
    rw [restrictParam_apply_inclusion le_rfl]
    rfl
  rw [faceSpace_parabolic F.roots F.chamber, hr] at hn
  exact mul_left_cancel₀ hn ((F.residual μ hμ).symm.trans (he μ))

end Frame

private theorem regular_restrict (hR : IsRootSet R) (ha : IsLeviSpace R a) (hb : b ≤ a)
    (hle : faceSpace R a Q ≤ b) {Λ : StrongDual ℝ a} (hΛ : Λ ∈ primeRegular R a Q) :
    restrictParam a b Λ ∈ primeRegular R b Q := by
  intro K hk
  rw [PrimeFace.subfaces hR ha hb hle] at hk
  have hk' := (faceSpace_mono (Finset.mem_filter.mp hk).2).trans hle
  rw [PrimeFace.nested hb hle, PrimeFace.nested hb hk',
    PrimeFace.restrict_nested hb hle, PrimeFace.restrict_nested hb hk']
  exact hΛ K hk

private theorem all_faces (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (hQ : Q ∈ faces R a) : Extends R a d Q := by
  induction Q using Finset.strongInductionOn generalizing a with
  | _ Q ih =>
    let b := faceSpace R a Q
    have hb : b ≤ a := faceSpace_le Q
    have hf := PrimeFace.flat hR ha hQ
    have hc := PrimeFace.chamber hR ha hQ
    have hdi := isFamily_inducedFamily hR hb hd
    obtain ⟨F⟩ := exists_frame hR hf hdi hc (fun K h hk => ih K h hf hdi hk)
    obtain ⟨g, hg, he⟩ := F.chamber_extension
    refine ⟨g ∘ restrictParam a b, hg.comp (contDiff_extendParam a b), fun Λ hΛ => ?_⟩
    rw [← PrimeFace.induced_prime hR ha hd hb le_rfl]
    exact he (regular_restrict hR ha hb le_rfl hΛ)

end PrimeSmooth

open PrimeSmooth in
theorem primeExtension (R : Finset E) (a : Submodule ℝ E)
    (d : Finset E → StrongDual ℝ a → ℂ) : PrimeExtensionStatement R a d := by
  intro hR ha hd Q hQ
  have hr : Dense (primeRegular R a Q) :=
    (regular_dense hR ha hd).mono fun _ h => (h Q hQ).1
  have hn : (𝓝[primeRegular R a Q] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hr 0)
  obtain ⟨g, hg, he⟩ := all_faces hR ha hd hQ
  have ht : Tendsto (dPrime R a d Q) (𝓝[primeRegular R a Q] 0) (𝓝 (g 0)) :=
    (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ h => (he h).symm)
  have hl : comparisonPrime R a d Q = g 0 := ht.limUnder_eq
  exact ⟨hr, hn, ⟨g, hg, he, hl.symm⟩, hl.symm ▸ ht⟩

end Langlands.Stabilization.Local.WeightedReal
