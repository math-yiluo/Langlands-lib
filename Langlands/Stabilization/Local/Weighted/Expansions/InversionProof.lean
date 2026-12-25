import Langlands.Stabilization.Local.Weighted.Expansions.Inversion
import Langlands.Endoscopy.Weighted.SplittingFaces
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.LinearAlgebra.GMFamiliesDescentProof

/-! # Proof of the inverse correction formula

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.3.2(4),
printed p. 281. The namespace `CorrectionMatrix` collects the facts on the root products
`correctionFamily a ρ b`: they are `(G, M)`-families, their Levi numbers are regular limits,
negating `ρ` multiplies the number of a Levi by the rank sign, and the product formula
`correction_mul` expresses the number of a product of two root products through the Levi
numbers of the first factor and the induced numbers of the second. -/

noncomputable section
open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open scoped Topology RealInnerProductSpace ContDiff

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

namespace CorrectionMatrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {ρ : a → a} {b : a → ℝ}

private theorem smooth_product (S : Finset E) : ContDiff ℝ ∞ (correctionFamily a ρ b S) := by
  unfold correctionFamily rootCorrection
  simp only [smul_apply, smul_eq_mul]
  apply contDiff_prod
  intro α _
  have he : ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => (2 : ℝ)⁻¹ * Λ (ρ α)) :=
    contDiff_const.mul (contDiff_id.clm_apply contDiff_const)
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp he).mul contDiff_const)

private theorem on_wall {P P' : Finset E} (hP : P ∈ parabolics R a)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α)
    {v : a} (h : ∀ α ∈ R, (∀ t : ℝ, restrictedRoot a α ≠ t • v) → (α ∈ P ↔ α ∈ P'))
    {Λ : StrongDual ℝ a} (hΛ : Λ v = 0) {α : a} (hα : α ∈ restrictedRoots a P)
    (hα' : α ∉ restrictedRoots a P') : rootCorrection a ρ b α ((2 : ℝ)⁻¹ • Λ) = 1 := by
  obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp hα
  obtain ⟨p,hp,rfl⟩ := mem_parabolics_iff.mp hP
  obtain ⟨hβR,hpos⟩ := Finset.mem_filter.mp hβ
  have hne : restrictedRoot a β ≠ 0 := fun he => hpos.ne'
    ((restrictedRoot_eq_zero_iff_forall_inner a β).mp he p hp.1)
  obtain ⟨t,ht⟩ := hρ _ (Finset.mem_image_of_mem _ hβR) hne
  have hex : ∃ c : ℝ, restrictedRoot a β = c • v := by
    by_contra! hn
    exact hα' (Finset.mem_image_of_mem _ ((h β hβR hn).mp hβ))
  obtain ⟨c,hc⟩ := hex
  rw [rootCorrection, ht, hc]
  simp [hΛ]

/-- A root product whose coefficient vectors are parallel to their nonzero roots is a
`(G, M)`-family: across a wall every factor of a root changing sign becomes one. -/
theorem isFamily_product
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) :
    IsFamily R a (correctionFamily a ρ b) := by
  refine ⟨fun S _ => smooth_product S, ?_⟩
  intro P hP P' hP' v hv Λ hΛ
  let s := restrictedRoots a P ∩ restrictedRoots a P'
  let f := fun α => rootCorrection a ρ b α ((2 : ℝ)⁻¹ • Λ)
  trans ∏ α ∈ s, f α
  · exact (Finset.prod_subset Finset.inter_subset_left fun α hα hn =>
      on_wall hP hρ hv.2.2 hΛ hα (fun h => hn (Finset.mem_inter.mpr ⟨hα,h⟩))).symm
  · exact Finset.prod_subset Finset.inter_subset_right fun α hα hn =>
      on_wall hP' hρ (fun β hβ t => (hv.2.2 β hβ t).symm) hΛ hα
        (fun h => hn (Finset.mem_inter.mpr ⟨h,hα⟩))

/-- The chamber sum of a `(G, M)`-family converges to its number `familyZeroValue` along the
parameters where no chamber denominator vanishes. -/
theorem regular_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c : Finset E → StrongDual ℝ a → ℂ} (hc : IsFamily R a c) :
    Tendsto (cM R a c) (𝓝[weightRegular R a] 0) (𝓝 (familyZeroValue R a c)) := by
  obtain ⟨z,hz⟩ := exists_tendsto_cM hR ha hc
  have : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  rwa [familyZeroValue, hz.limUnder_eq]

/-- The roots of the Levi component of a face are the roots vanishing on its Levi space. -/
theorem face_roots (hR : IsRootSet R) {Q : Finset E} (hQ : Q ∈ faces R a) :
    leviRoots R Q = R.filter fun β => restrictedRoot (faceSpace R a Q) β = 0 := by
  obtain ⟨q,hq,rfl⟩ := mem_faces_iff.mp hQ
  ext β
  rw [mem_leviRoots_posSet hR, Finset.mem_filter, restrictedRoot_eq_zero_iff_forall_inner]
  refine and_congr_right fun hβ => ⟨fun he x hx =>
    ((mem_faceSpace_posSet hR a).mp hx).2 β hβ he, fun he => he q ?_⟩
  exact (mem_faceSpace_posSet hR a).mpr ⟨hq,fun _ _ h => h⟩

private theorem cut_lines (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α)
    (Q : Finset E) : ∀ α ∈ restrictedRoots a (leviRoots R Q), α ≠ 0 → ∃ t : ℝ, ρ α = t • α :=
  fun α hα => hρ α (Finset.image_mono (restrictedRoot a) (Finset.filter_subset _ R) hα)

private theorem split_product (hR : IsRootSet R) {Q S : Finset E} (hQ : Q ∈ faces R a)
    (hS : S ∈ parabolics (leviRoots R Q) a) (Λ : StrongDual ℝ a) :
    correctionFamily a ρ b (Q ∪ S) Λ = correctionFamily a ρ b Q Λ * correctionFamily a ρ b S Λ := by
  have hd : Disjoint (restrictedRoots a Q) (restrictedRoots a S) := by
    obtain ⟨q,hq,rfl⟩ := mem_faces_iff.mp hQ
    obtain ⟨p,_,rfl⟩ := mem_parabolics_iff.mp hS
    refine Finset.disjoint_left.mpr fun α hα hα' => ?_
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hα'
    have huq := (Finset.mem_filter.mp hu).2
    have hvq := ((mem_leviRoots_posSet hR).mp (Finset.mem_filter.mp hv).1).2
    rw [← inner_restrictedRoot hq, ← he, inner_restrictedRoot hq, hvq] at huq
    exact lt_irrefl _ huq
  unfold correctionFamily restrictedRoots
  rw [Finset.image_union]
  exact Finset.prod_union hd

private theorem face_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α)
    {Q : Finset E} (hQ : Q ∈ faces R a) :
    Tendsto (cQM R a (correctionFamily a ρ b) Q) (𝓝[weightRegular (leviRoots R Q) a] 0)
      (𝓝 (leviCorrection R a (faceSpace R a Q) (correctionFamily a ρ b))) := by
  rw [leviCorrection, ← face_roots hR hQ]
  have ht := regular_limit (isRootSet_leviRoots hR hQ) (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)
    (isFamily_product (b := b) (cut_lines hρ Q))
  have hu : Tendsto (correctionFamily a ρ b Q) (𝓝[weightRegular (leviRoots R Q) a] 0) (𝓝 1) := by
    have h := (smooth_product (ρ := ρ) (b := b) Q).continuous.tendsto 0
    rw [show correctionFamily a ρ b Q 0 = 1 by simp [correctionFamily, rootCorrection]] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ht' := hu.mul ht
  rw [one_mul] at ht'
  refine ht'.congr fun Λ => ?_
  rw [cQM, cM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS => by rw [split_product hR hQ hS, mul_assoc]

/-- Every chamber of `a` has `dim a - dim 𝔞_G` simple roots. -/
theorem rank_eq (hR : IsRootSet R) (ha : IsLeviSpace R a) {P : Finset E}
    (hP : P ∈ parabolics R a) : Fintype.card (simpleRoots a P) =
      Module.finrank ℝ a - Module.finrank ℝ (centralSpace R) := by
  rw [← Module.finrank_eq_card_basis (chamberBasis hR ha hP)]
  have h := Submodule.finrank_add_inf_finrank_orthogonal (GMFamily.centralSpace_le_of_isLeviSpace ha)
  rw [inf_comm] at h
  unfold relativeSpace
  omega

private theorem theta_scale (hR : IsRootSet R) (ha : IsLeviSpace R a) {P : Finset E}
    (hP : P ∈ parabolics R a) (s : ℝ) (Λ : StrongDual ℝ a) :
    theta a P (s • Λ) = (s : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)) *
      theta a P Λ := by
  simp only [theta, thetaOf, smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_left_comm Complex.I (s : ℂ), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    rank_eq hR ha hP]
  ring

/-- Dilating the parameter of a `(G, M)`-family by `s ≠ 0` multiplies its number by
`s ^ (dim a - dim 𝔞_G)`. -/
theorem scale_number (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c d : Finset E → StrongDual ℝ a → ℂ} (hc : IsFamily R a c) (hd : IsFamily R a d)
    {s : ℝ} (hs : s ≠ 0) (he : ∀ P Λ, d P Λ = c P (s • Λ)) :
    familyZeroValue R a d = (s : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)) *
      familyZeroValue R a c := by
  let l := 𝓝[weightRegular R a] (0 : StrongDual ℝ a)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have ht : Tendsto (fun Λ => s • Λ) l l := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc' : Continuous (fun Λ : StrongDual ℝ a => s • Λ) := by fun_prop
      simpa using (hc'.tendsto (0 : StrongDual ℝ a)).mono_left (show l ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with Λ hΛ
      intro P hP
      rw [theta_scale hR ha hP]
      exact mul_ne_zero (pow_ne_zero _ hs') (hΛ P hP)
  refine tendsto_nhds_unique (regular_limit hR ha hd) (((regular_limit hR ha hc).comp ht).const_mul
    ((s : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R))) |>.congr fun Λ => ?_)
  rw [Function.comp_apply, cM, cM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [he, theta_scale hR ha hP, mul_inv]
  field_simp

/-- The constant family one has number one when `a = 𝔞_G` and zero otherwise. -/
theorem constant_number (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    familyZeroValue R a (fun _ _ => 1) = if a = centralSpace R then 1 else 0 := by
  have hc : IsFamily R a (fun _ _ => 1) := ⟨fun _ _ => contDiff_const,
    fun _ _ _ _ _ _ _ _ => rfl⟩
  by_cases h : a = centralSpace R
  · rw [ite_eq_left h]
    have he (P : Finset E) (hP : P ∈ parabolics R a) : P = ∅ := by
      obtain ⟨p,hp,rfl⟩ := mem_parabolics_iff.mp hP
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro β hβ
      obtain ⟨hβR,hβp⟩ := Finset.mem_filter.mp hβ
      exact hβp.ne' ((mem_centralSpace_iff.mp (h ▸ hp.1 : p ∈ centralSpace R)) β hβR)
    have hpar : parabolics R a = {∅} := by
      obtain ⟨p,hp⟩ := exists_regular_point R a
      have hp' : posSet R p ∈ parabolics R a := mem_parabolics_iff.mpr ⟨_,hp,rfl⟩
      ext P
      rw [Finset.mem_singleton]
      exact ⟨he P, fun hP => by rw [hP, ← he _ hp']; exact hp'⟩
    have : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
    refine tendsto_nhds_unique (regular_limit hR ha hc) (tendsto_const_nhds.congr fun Λ => ?_)
    simp [cM, hpar, theta_empty]
  rw [ite_eq_right h]
  have hr := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (GMFamily.centralSpace_le_of_isLeviSpace ha) (Ne.symm h))
  have hn : (2 : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)) ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ (show (1 : ℕ) < 2 by decide) (Nat.sub_ne_zero_of_lt hr)).ne'
  have he := scale_number hR ha hc hc (s := 2) (by norm_num) (fun _ _ => rfl)
  rw [Complex.ofReal_ofNat] at he
  exact (mul_eq_zero.mp (show ((2 : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R))
    - 1) * familyZeroValue R a (fun _ _ => 1) = 0 by rw [sub_mul, one_mul, ← he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)

private theorem opposite_lines (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) :
    ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, (-ρ) α = t • α := by
  intro α hα hn
  obtain ⟨t,ht⟩ := hρ α hα hn
  exact ⟨-t, by rw [Pi.neg_apply, ht, neg_smul]⟩

private theorem sign_number (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α)
    {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    leviCorrection R a L (correctionFamily a (-ρ) b) =
      (-1 : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ L) *
        leviCorrection R a L (correctionFamily a ρ b) := by
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hL
  have hz : centralSpace (leviRoots R Q) = faceSpace R a Q := by
    obtain ⟨q,hq,rfl⟩ := mem_faces_iff.mp hQ
    rw [faceSpace_posSet_eq hR ha hq]
    ext x
    rw [mem_centralSpace_iff, mem_leviSpaceOf_iff]
    simp only [mem_leviRoots_posSet hR, and_imp]
  unfold leviCorrection
  rw [← face_roots hR hQ]
  have he := scale_number (isRootSet_leviRoots hR hQ) (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)
    (isFamily_product (b := b) (cut_lines hρ Q)) (isFamily_product (b := b) (cut_lines (opposite_lines hρ) Q))
    (s := -1) (by norm_num) (by intro S Λ; simp [correctionFamily, rootCorrection])
  rw [← congrArg (fun V : Submodule ℝ E => Module.finrank ℝ V) hz]
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using he

private theorem inverse_product :
    familyMul a (correctionFamily a (-ρ) b) (correctionFamily a ρ b) = (fun _ _ => 1) := by
  funext S Λ
  rw [familyMul, correctionFamily, correctionFamily, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro α _
  simp [rootCorrection, ← Complex.exp_add]

private theorem dense_regular (R : Finset E) (B : Finset a) (hB : 0 ∉ B) :
    Dense {Λ : StrongDual ℝ a | OffWalls R a Λ ∧ ∀ x ∈ B, Λ x ≠ 0} := by
  let s := (restrictedRoots a R).erase 0 ∪ B
  let l : a → StrongDual ℝ a →L[ℝ] ℝ := fun x => ContinuousLinearMap.apply ℝ ℝ x
  have hn : ∀ x ∈ s, l x ≠ 0 := by
    intro x hx he
    have hz : l x (innerSL ℝ x) = 0 := by rw [he]; rfl
    change innerSL ℝ x x = 0 at hz
    rw [innerSL_apply_apply] at hz
    have h0 := inner_self_eq_zero.mp hz
    simp [s,h0,hB] at hx
  have hd := dense_nonzero_forms (V := StrongDual ℝ a) s l hn
  refine hd.mono fun Λ hΛ => ⟨fun β hβ hn => ?_,fun x hx => ?_⟩
  · exact hΛ _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn,Finset.mem_image_of_mem _ hβ⟩))
  · exact hΛ x (Finset.mem_union_right _ hx)

private theorem extend_regular (hR : IsRootSet R) {L : Submodule ℝ E} (hLa : L ≤ a)
    {Q : Finset E} (hQ : Q ∈ faces R a) (hs : L ⊔ faceSpace R a Q = a)
    {Λ : StrongDual ℝ L} (hΛ : OffWalls R L Λ) :
    OffWalls (leviRoots R Q) a (extendParam L a Λ) := by
  intro β hβ hn
  have hβL : restrictedRoot L β ≠ 0 := by
    intro he
    apply hn
    rw [restrictedRoot_eq_zero_iff_forall_inner]
    intro x hx
    rw [← hs] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [face_roots hR hQ] at hβ
    rw [inner_add_right, (restrictedRoot_eq_zero_iff_forall_inner _ β).mp he y hy,
      (restrictedRoot_eq_zero_iff_forall_inner _ β).mp (Finset.mem_filter.mp hβ).2 z hz, add_zero]
  change Λ (restrictedRoot L (restrictedRoot a β : E)) ≠ 0
  rw [restrictedRoot_nested hLa]
  exact hΛ β (Finset.mem_filter.mp hβ).1 hβL

private theorem induced_number (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α)
    {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    familyZeroValue R L (inducedFamily R L a (correctionFamily a ρ b)) =
      ∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) * leviCorrection R a K (correctionFamily a ρ b) := by
  obtain ⟨hLa,hL'⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  have hz := GMFamily.centralSpace_le_of_isLeviSpace hL'
  obtain ⟨ξ,hξ⟩ := WeightProjection.exists_transverseOffset R hLa
  have hreg : ∀ K ∈ leviSpaces R a, dDescent L (centralSpace R) a K ≠ 0 →
      ∀ p : E, p ∈ K ⊓ (centralSpace R)ᗮ → p - ξ ∈ L ⊓ (centralSpace R)ᗮ →
        GMFamily.IsRegular R K p := by
    intro K hK hd p hp hpx
    have hpa := ((mem_leviSpaces_iff hR ha K).mp hK).1 hp.1
    have he := WeightProjection.faceSpace_posSet_eq_of_descent hR ha le_rfl hz hLa hξ hK hd hp.1 hpx
    rw [faceSpace_posSet_eq hR ha hpa] at he
    rw [← he]
    exact isRegular_leviSpaceOf p
  let r := correctionFamily a ρ b
  have hr : IsFamily R a r := isFamily_product hρ
  obtain ⟨B,hB,hD⟩ := descentFormula R L a hR ha hL' hLa r hr ξ hξ.1 hreg
  let U := {Λ : StrongDual ℝ L | OffWalls R L Λ ∧ ∀ x ∈ B, Λ x ≠ 0}
  have : (𝓝[U] (0 : StrongDual ℝ L)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_regular R B hB 0)
  have ht := (regular_limit hR hL' (isFamily_inducedFamily hR hLa hr)).mono_left
    (nhdsWithin_mono 0 (show U ⊆ weightRegular R L from fun _ hΛ _ hS =>
      theta_ne_zero_of_offWalls hR hL' subset_rfl hS hΛ.1))
  let g (K : Submodule ℝ E) (Λ : StrongDual ℝ L) := (dCoeff R a L K : ℂ) *
    cQM R a r (descentSection R L (centralSpace R) ξ K) (extendParam L a Λ)
  have he : cM R L (inducedFamily R L a r) =ᶠ[𝓝[U] 0]
      fun Λ => ∑ K ∈ leviSpaces R a, g K Λ := by
    filter_upwards [self_mem_nhdsWithin] with Λ hΛ
    exact hD Λ hΛ.2
  refine tendsto_nhds_unique (ht.congr' he) (tendsto_finsetSum _ fun K hK => ?_)
  by_cases hd : dCoeff R a L K = 0
  · simp [g, hd]
  obtain ⟨p,hp,hpx,hQ,hface⟩ := WeightProjection.exists_descentPoint hR ha le_rfl hz hLa hξ hK hd
  have hP : posSet R p ∈ faces R a := mem_faces_iff.mpr ⟨p,hp,rfl⟩
  have hs : L ⊔ faceSpace R a (posSet R p) = a := by
    rw [hface]
    apply hξ.2 K hK
    have hpk : p ∈ K := by
      rw [← hface]
      exact (mem_faceSpace_posSet hR a).mpr ⟨hp, fun _ _ h => h⟩
    rw [show ξ = -(p - ξ) + p by abel]
    exact Submodule.add_mem_sup (L.neg_mem hpx.1) hpk
  have hf := face_limit (b := b) hR ha hρ hP
  rw [hface] at hf
  have ht' : Tendsto (extendParam L a) (𝓝[U] 0) (𝓝[weightRegular (leviRoots R (posSet R p)) a] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h := (extendParamL L a).continuous.tendsto 0
      rw [map_zero, coe_extendParamL] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Λ hΛ
      intro S hS
      exact theta_ne_zero_of_offWalls (isRootSet_leviRoots hR hP)
        (isLeviSpace_leviRoots_of_mem_faces hR ha hP) subset_rfl hS (extend_regular hR hLa hP hs hΛ.1)
  unfold g
  rw [hQ]
  exact (hf.comp ht').const_mul _

private theorem split_numbers {σ : a → a} {c : a → ℝ}
    (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hσ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, σ α = t • α)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) :
    familyZeroValue R a (familyMul a (correctionFamily a σ c) (correctionFamily a ρ b)) =
      ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) *
        leviCorrection R a L (correctionFamily a σ c) *
        leviCorrection R a K (correctionFamily a ρ b) := by
  obtain ⟨D⟩ := SplittingFaces.nonempty hR ha
  let r := correctionFamily a ρ b
  let r' := correctionFamily a σ c
  have hr : IsFamily R a r := isFamily_product hρ
  have hr' : IsFamily R a r' := isFamily_product hσ
  have hc : IsFamily R a (familyMul a r' r) := by
    refine ⟨fun P hP => (hr'.1 P hP).mul (hr.1 P hP), ?_⟩
    intro P hP Q hQ v hv Λ hΛ
    simp only [familyMul, hr'.2 P hP Q hQ v hv Λ hΛ, hr.2 P hP Q hQ v hv Λ hΛ]
  let U := {Λ : StrongDual ℝ a | OffWalls R a Λ}
  have : (𝓝[U] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((dense_offWalls (R := R) (a := a)) 0)
  have ht := (regular_limit hR ha hc).mono_left
    (nhdsWithin_mono 0 (show U ⊆ weightRegular R a from fun _ hΛ _ hS =>
      theta_ne_zero_of_offWalls hR ha subset_rfl hS hΛ))
  let g (L K : Submodule ℝ E) (Λ : StrongDual ℝ a) := (dCoeff R a L K : ℂ) *
    cQM R a r' (D.pair L K).1 Λ * cQM R a r (D.pair L K).2 Λ
  have he : cM R a (familyMul a r' r) =ᶠ[𝓝[U] 0]
      fun Λ => ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, g L K Λ := by
    filter_upwards [self_mem_nhdsWithin] with Λ hΛ
    obtain ⟨y,rfl⟩ := (InnerProductSpace.toDual ℝ a).surjective Λ
    exact alternateSplitting_of_offWalls hR ha hr' hr (fun S => (smooth_product S).continuous)
      (fun S => (smooth_product S).continuous) D.ξ D.reg (y := y) hΛ
  refine tendsto_nhds_unique (ht.congr' he) (tendsto_finsetSum _ fun L hL =>
    tendsto_finsetSum _ fun K hK => ?_)
  by_cases hd : dCoeff R a L K = 0
  · simp [g, hd]
  obtain ⟨hQ,hQL,hP,hPK⟩ := D.faces hR ha hL hK hd
  have hsub {S : Finset E} (hS : S ∈ faces R a) : U ⊆ weightRegular (leviRoots R S) a :=
    fun _ hΛ _ hT => theta_ne_zero_of_offWalls (isRootSet_leviRoots hR hS)
      (isLeviSpace_leviRoots_of_mem_faces hR ha hS) (Finset.filter_subset _ _) hT hΛ
  have t₁ := (face_limit (b := c) hR ha hσ hQ).mono_left (nhdsWithin_mono 0 (hsub hQ))
  have t₂ := (face_limit (b := b) hR ha hρ hP).mono_left (nhdsWithin_mono 0 (hsub hP))
  rw [hQL] at t₁
  rw [hPK] at t₂
  exact (t₁.const_mul _).mul t₂

/-- The product formula `(r'r)_M = ∑_L r'^L_M r_L` for two root products with arbitrary real
logarithms: the number of the product family is the sum over `L ∈ 𝓛(M)` of the Levi number of
the first factor times the number of the family induced on `L` by the second. -/
theorem correction_mul {σ : a → a} {c : a → ℝ} (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hσ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, σ α = t • α)
    (hρ : ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) :
    familyZeroValue R a (familyMul a (correctionFamily a σ c) (correctionFamily a ρ b)) =
      ∑ L ∈ leviSpaces R a, leviCorrection R a L (correctionFamily a σ c) *
        familyZeroValue R L (inducedFamily R L a (correctionFamily a ρ b)) := by
  rw [split_numbers hR ha hσ hρ]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [induced_number hR ha hρ hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  ring

end CorrectionMatrix
open CorrectionMatrix

/-- MW II.3.2(4), with the two factors evaluated as regular limits. -/
theorem inversion : InversionStatement.{u} := by
  intro E _ _ _ R a hR ha ρ b hρ
  dsimp only
  rw [← constant_number hR ha, ← inverse_product (ρ := ρ) (b := b),
    correction_mul hR ha (opposite_lines hρ) hρ]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [sign_number hR ha hρ hL]

end Langlands.Stabilization.Local.Weighted.Expansions
