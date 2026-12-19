import Langlands.Endoscopy.Weighted.WeightHull
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetBounds
import Langlands.LinearAlgebra.GMFamilySmoothExtension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.LocallyConvex.Separation

/-! # The regular chamber sum as a projected volume

The Fourier test identity makes the sum of signed cone indicators independent of the
regular direction almost everywhere. Supporting inequalities and separation then identify
it with the hull indicator, including when the positive orthogonal set degenerates. -/

noncomputable section

open scoped RealInnerProductSpace SchwartzMap Topology FourierTransform
open Classical Filter MeasureTheory Complex
open Langlands.Analysis Langlands.GMFamily

universe u
namespace Langlands.Endoscopy.Weighted
namespace Hull

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- At a point of the chamber `P`, every other chamber has a negative simple root. -/
private theorem negative_simple (hR : IsRootSet R) (w : a)
    (hP : posSet R (w : E) ∈ parabolics R a) {Q : Finset E} (hQ : Q ∈ parabolics R a)
    (hne : Q ≠ posSet R (w : E)) : ∃ v : simpleRoots a Q, ⟪(v : a), w⟫ < 0 := by
  by_contra! hall
  have hsub := (posSet_subset_iff_nonneg hR hQ w).mpr
    (nonneg_posSet_of_nonneg_simpleRoots hQ w hall)
  exact hne (parabolic_eq_of_subset hR hP (parabolics_subset_faces R a hQ) hsub).symm

/-- Crossing a wall separating `Q` from `P` decreases the number of roots of `P`
missing in `Q`. This also works for several roots on the same line. -/
private theorem step (w : a) {Q Q' : Finset E}
    (hQ : Q ∈ parabolics R a) (hQ' : Q' ∈ parabolics R a) {v : a}
    (hadj : IsAdjacentAlong R a Q Q' v) (hv : ⟪v, w⟫ < 0) :
    (posSet R (w : E) \ Q').card < (posSet R (w : E) \ Q).card ∧
      -v ∈ restrictedRoots a (posSet R (w : E)) := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hQ
  let z : a := ⟨y, hy.1⟩
  have hz : 0 < ⟪v, z⟫ := simpleRoot_pos (R := R) (h := z) hadj.1
  obtain ⟨α, hα, hαv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hadj.2.1).1
  have hαR := (Finset.mem_powerset.mp (Finset.mem_filter.mp hQ').1) hα
  have hαP : α ∈ posSet R (w : E) := by
    refine Finset.mem_filter.mpr ⟨hαR, ?_⟩
    rw [← inner_restrictedRoot_subtype a α w, hαv, inner_neg_left, neg_pos]
    exact hv
  have hαQ : α ∉ posSet R y := by
    intro h
    have h' : 0 < ⟪α, (z : E)⟫ := (Finset.mem_filter.mp h).2
    rw [← inner_restrictedRoot_subtype a α z, hαv, inner_neg_left, neg_pos] at h'
    exact (lt_asymm hz h')
  refine ⟨Finset.card_lt_card ?_, Finset.mem_image.mpr ⟨α, hαP, hαv⟩⟩
  refine ⟨?_, fun h => (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hαP, hαQ⟩))).2 hα⟩
  intro β hβ
  obtain ⟨hβP, hβQ'⟩ := Finset.mem_sdiff.mp hβ
  refine Finset.mem_sdiff.mpr ⟨hβP, fun hβQ => hβQ' ((hadj.2.2 β
    (Finset.mem_filter.mp hβP).1 ?_).mp hβQ)⟩
  intro t ht
  have hp : 0 < ⟪β, (w : E)⟫ := (Finset.mem_filter.mp hβP).2
  have hq : 0 < ⟪β, (z : E)⟫ := (Finset.mem_filter.mp hβQ).2
  rw [← inner_restrictedRoot_subtype a β w, ht, real_inner_smul_left] at hp
  rw [← inner_restrictedRoot_subtype a β z, ht, real_inner_smul_left] at hq
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (pos_of_mul_pos_left hq hz.le).le hv.le)

/-- The vertex indexed by `P` maximizes every form nonnegative on its simple roots. -/
private theorem vertex_max (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {P : Finset E} (hP : P ∈ parabolics R a) (l : a →ₗ[ℝ] ℝ)
    (hl : ∀ i : simpleRoots a P, 0 ≤ l i) {Q : Finset E} (hQ : Q ∈ parabolics R a) :
    l (Y Q) ≤ l (Y P) := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hP
  let w : a := ⟨x, hx.1⟩
  let P := posSet R (w : E)
  have hP : P ∈ parabolics R a := mem_parabolics_iff.mpr ⟨x, hx, rfl⟩
  induction Q using (measure fun Q : Finset E => (P \ Q).card).wf.induction with
  | h Q ih =>
    by_cases he : Q = P
    · rw [he]
    obtain ⟨v, hv⟩ := negative_simple hR w hP hQ he
    obtain ⟨Q', hQ', hadj⟩ := exists_adjacentAlong hR ha hQ v.property
    obtain ⟨hlt, hvP⟩ := step w hQ hQ' hadj hv
    refine le_trans ?_ (ih Q' hlt hQ')
    obtain ⟨r, hr, hdiff⟩ := hY Q hQ Q' hQ' v hadj
    have hneg : 0 ≤ l (-(v : a)) := by
      obtain ⟨c, hc⟩ := exists_simpleRoot_combination hP hvP
      rw [hc, map_sum]
      exact Finset.sum_nonneg fun i _ => by rw [map_nsmul]; exact nsmul_nonneg (hl i) _
    rw [map_neg, neg_nonneg] at hneg
    rw [← sub_nonpos, ← map_sub, hdiff, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr hneg

variable (R a) in
private def vertex (Y : Finset E → a) (P : parabolics R a) : relativeSpace R a :=
  (relativeSpace R a).orthogonalProjectionOnto (Y P.val : E)

variable (R a) in
private def body (Y : Finset E → a) : Set (relativeSpace R a) :=
  convexHull ℝ (Set.range (vertex R a Y))

private theorem coord_nonneg (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y) {x : relativeSpace R a}
    (hx : x ∈ body R a Y) (P : parabolics R a) (i : simpleRoots a P.val) :
    0 ≤ (chamberBasis hR ha P.property).equivFun (vertex R a Y P - x) i := by
  let b := chamberBasis hR ha P.property
  let p := (relativeSpace R a).orthogonalProjectionOnto.toLinearMap.comp a.subtype
  have hp (j : simpleRoots a P.val) : p j = b j := by
    change (relativeSpace R a).orthogonalProjectionOnto ((j : a) : E) = b j
    rw [← chamberBasis_apply hR ha P.property j, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have h : body R a Y ⊆ {z | b.coord i z ≤ b.coord i (vertex R a Y P)} := by
    refine convexHull_min ?_ (convex_halfSpace_le (b.coord i).isLinear _)
    rintro _ ⟨Q, rfl⟩
    refine vertex_max hR ha hY P.property ((b.coord i).comp p) ?_ Q.property
    intro j
    rw [LinearMap.comp_apply, hp, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split <;> simp
  change 0 ≤ b.coord i (vertex R a Y P - x)
  rw [map_sub, sub_nonneg]
  exact h hx

section Cones
variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι]

private def cone (b : Module.Basis ι ℝ V) (d : ι → ℝ) (y : V) : Set V :=
  (fun x => b.equivFun (y - x)) ⁻¹' orientedOrthant d

private theorem cone_mem_iff (b : Module.Basis ι ℝ V) (d : ι → ℝ) (y x : V) :
    x ∈ cone b d y ↔ ∀ i, if 0 < d i then 0 < b.equivFun (y - x) i
      else b.equivFun (y - x) i < 0 := by
  simp only [cone, Set.mem_preimage, orientedOrthant_eq, Set.mem_univ_pi]
  apply forall_congr'
  intro i
  split <;> rfl

variable [MeasurableSpace V] [BorelSpace V]

private theorem cone_measurable (b : Module.Basis ι ℝ V) (d : ι → ℝ) (y : V) :
    MeasurableSet (cone b d y) :=
  (measurableSet_orientedOrthant d).preimage
    (b.equivFunL.continuous.comp (continuous_const.sub continuous_id)).measurable

variable [FiniteDimensional ℝ V]

private theorem ae_coord_ne (b : Module.Basis ι ℝ V) (y : V) (i : ι) :
    ∀ᵐ x : V, b.equivFun (y - x) i ≠ 0 := by
  have hn : LinearMap.ker (b.coord i) ≠ ⊤ := by
    intro h
    have hi : b i ∈ LinearMap.ker (b.coord i) := h ▸ Submodule.mem_top
    simp [LinearMap.mem_ker, Module.Basis.coord_apply] at hi
  have he : ∀ᵐ z : V, b.coord i z ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume _ hn
  exact (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae he

end Cones

private def direction (ξ : relativeSpace R a) (P : parabolics R a) : simpleRoots a P.val → ℝ :=
  fun v => -dualParam R a ξ (v : a)

private def signed (hR : IsRootSet R) (ha : IsLeviSpace R a) (Y : Finset E → a)
    (ξ x : relativeSpace R a) : ℂ :=
  ∑ P : parabolics R a, (cone (chamberBasis hR ha P.property) (direction ξ P)
    (vertex R a Y P)).indicator (fun _ => orthantSign (direction ξ P)) x

private theorem signed_inside (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {ξ : relativeSpace R a} (hξ : OffWalls R a (dualParam R a ξ))
    {x : relativeSpace R a} (hx : x ∈ body R a Y)
    (hx' : ∀ P : parabolics R a, ∀ i : simpleRoots a P.val,
      (chamberBasis hR ha P.property).equivFun (vertex R a Y P - x) i ≠ 0) :
    signed hR ha Y ξ x = 1 := by
  let w : a := ⟨-(ξ : E), a.neg_mem ξ.property.1⟩
  have hw : IsRegular R a (w : E) := ⟨w.property, fun α hα hn => by
    change ⟪α, -(ξ : E)⟫ ≠ 0
    rw [inner_neg_right, neg_ne_zero, real_inner_comm]
    exact (offWalls_dualParam_iff ξ).mp hξ α hα hn⟩
  let P : parabolics R a := ⟨posSet R (w : E), mem_parabolics_iff.mpr ⟨_, hw, rfl⟩⟩
  have hd (Q : parabolics R a) (i : simpleRoots a Q.val) : direction ξ Q i = ⟪(i : a), w⟫ := by
    change -⟪(ξ : E), ((i : a) : E)⟫ = ⟪((i : a) : E), -(ξ : E)⟫
    rw [inner_neg_right, real_inner_comm]
  have hp (i : simpleRoots a P.val) : 0 < direction ξ P i := by
    rw [hd]
    exact simpleRoot_pos (R := R) (h := w) i.property
  rw [signed, Fintype.sum_eq_single P]
  · rw [Set.indicator_of_mem, orthantSign]
    · exact Finset.prod_eq_one fun i _ => ite_eq_left (hp i)
    · rw [cone_mem_iff]
      intro i
      rw [ite_eq_left (hp i)]
      exact lt_of_le_of_ne (coord_nonneg hR ha hY hx P i) (hx' P i).symm
  · intro Q hQ
    apply Set.indicator_of_notMem
    intro hc
    obtain ⟨i, hi⟩ := negative_simple hR w P.property Q.property (fun e => hQ (Subtype.ext e))
    have hi' := (cone_mem_iff _ _ _ _).mp hc i
    rw [hd, ite_eq_right (not_lt.mpr hi.le)] at hi'
    exact hi'.not_ge (coord_nonneg hR ha hY hx Q i)

/-- Every cone oriented by `ξ` lies in the half-space above its vertex for `ξ`. -/
private theorem signed_outside (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (Y : Finset E → a) {ξ x : relativeSpace R a}
    (hx : ∀ P, ⟪ξ, x⟫ < ⟪ξ, vertex R a Y P⟫) : signed hR ha Y ξ x = 0 := by
  apply Finset.sum_eq_zero
  intro P _
  apply Set.indicator_of_notMem
  intro hc
  let b := chamberBasis hR ha P.property
  let y := vertex R a Y P
  have hle : ⟪ξ, y - x⟫ ≤ 0 := by
    have hs : y - x = ∑ i, b.equivFun (y - x) i • b i := by
      rw [← Module.Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    rw [hs, inner_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    have hi := (cone_mem_iff _ _ _ _).mp hc i
    have hd : direction ξ P i = -⟪ξ, b i⟫ := by
      change -⟪(ξ : E), ((i : a) : E)⟫ = -⟪(ξ : E), ((b i : relativeSpace R a) : E)⟫
      rw [chamberBasis_apply hR ha P.property]
    simp only [hd, neg_pos] at hi
    rw [real_inner_smul_right]
    split at hi
    · exact mul_nonpos_of_nonneg_of_nonpos hi.le (by assumption : ⟪ξ, b i⟫ < 0).le
    · exact mul_nonpos_of_nonpos_of_nonneg hi.le (le_of_not_gt (by assumption))
  rw [inner_sub_right, sub_nonpos] at hle
  exact (hx P).not_ge hle

private theorem compact_body (Y : Finset E → a) : IsCompact (body R a Y) :=
  (Set.finite_range (vertex R a Y)).isCompact_convexHull ℝ

variable [MeasurableSpace E] [BorelSpace E]

private theorem signed_locallyIntegrable (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (Y : Finset E → a) (ξ : relativeSpace R a) : LocallyIntegrable (signed hR ha Y ξ) := by
  unfold signed
  exact locallyIntegrable_finsetSum _ fun P _ =>
    (continuous_const.locallyIntegrable).indicator (cone_measurable _ _ _)

private theorem signed_eq_indicator (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {ξ : relativeSpace R a} (hξ : OffWalls R a (dualParam R a ξ))
    (h : ∀ η : relativeSpace R a, OffWalls R a (dualParam R a η) →
      signed hR ha Y ξ =ᵐ[volume] signed hR ha Y η) :
    signed hR ha Y ξ =ᵐ[volume] (body R a Y).indicator (fun _ => 1) := by
  let V := relativeSpace R a
  obtain ⟨D, hD, hc, hd⟩ := (Measure.dense_of_ae (ae_offWalls ha)).exists_countable_dense_subset
  have hall : ∀ᵐ x : V, ∀ η ∈ D, signed hR ha Y ξ x = signed hR ha Y η x :=
    (ae_ball_iff hc).mpr fun η hη => h η (hD hη)
  have hn : ∀ᵐ x : V, ∀ P : parabolics R a, ∀ i : simpleRoots a P.val,
      (chamberBasis hR ha P.property).equivFun (vertex R a Y P - x) i ≠ 0 :=
    ae_all_iff.mpr fun P => ae_all_iff.mpr fun i => ae_coord_ne _ _ _
  filter_upwards [hall, hn] with x hx hn'
  by_cases hx' : x ∈ body R a Y
  · rw [Set.indicator_of_mem hx']
    exact signed_inside hR ha hY hξ hx' hn'
  rw [Set.indicator_of_notMem hx']
  obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (compact_body Y).isClosed hx'
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ V).surjective f
  let U := {η : V | ∀ P, ⟪η, x⟫ < ⟪η, vertex R a Y P⟫}
  have hu : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
  have hz : -z ∈ U := by
    intro P
    rw [inner_neg_left, inner_neg_left, neg_lt_neg_iff]
    exact (hf _ (subset_convexHull ℝ _ (Set.mem_range_self P))).trans hr
  obtain ⟨η, hη, he⟩ := hd.exists_mem_open hu ⟨_, hz⟩
  rw [hx η hη]
  exact signed_outside hR ha Y he

section Fourier
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem integral_cone {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (d : ι → ℝ) (y : V) (F : V → ℂ) :
    (∫ x, (cone b d y).indicator (fun _ => orthantSign d) x * F x) =
      (gramVolume (fun i => b i) : ℂ) * (orthantSign d *
        ∫ X in orientedOrthant d, F (y - ∑ i, X i • b i)) := by
  let g : V → ℂ := fun x => (cone b d y).indicator (fun _ => orthantSign d) x * F x
  have h := integral_eq_gramVolume_mul b (fun z => g (y - z))
  rw [integral_sub_left_eq_self g] at h
  rw [h, ← integral_indicator (measurableSet_orientedOrthant d)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have hm : (y - ∑ i, X i • b i) ∈ cone b d y ↔ X ∈ orientedOrthant d := by
    rw [cone, Set.mem_preimage, sub_sub_cancel, ← Module.Basis.equivFun_symm_apply,
      LinearEquiv.apply_symm_apply]
  by_cases hx : X ∈ orientedOrthant d
  · simp only [g, Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx]
  · simp only [g, Set.indicator_of_notMem (mt hm.mp hx), Set.indicator_of_notMem hx,
      zero_mul, mul_zero]

private theorem integrable_phase (u : 𝓢(V, ℂ)) : Integrable (phaseFourier u) := by
  simp_rw [show phaseFourier (u : V → ℂ) = fun x => 𝓕 (u : V → ℂ) (-(2 * Real.pi)⁻¹ • x)
    from funext (phaseFourier_eq_fourier u)]
  rw [integrable_comp_smul_iff _ _ (by exact neg_ne_zero.mpr (by positivity)),
    ← SchwartzMap.fourier_coe]
  exact (𝓕 u).integrable

private theorem phase_surjective (v : 𝓢(V, ℂ)) : ∃ u : 𝓢(V, ℂ), phaseFourier u = v := by
  let e := (LinearEquiv.smulOfNeZero ℝ V (-(2 * Real.pi)⁻¹)
    (neg_ne_zero.mpr (by positivity))).toContinuousLinearEquiv
  let w := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm v
  refine ⟨𝓕⁻ w, funext fun x => ?_⟩
  rw [phaseFourier_eq_fourier, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  change v (e.symm (e x)) = v x
  rw [e.symm_apply_apply]

private theorem ae_eq_tests {f g : V → ℂ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (h : ∀ u : 𝓢(V, ℂ), (∫ x, f x * u x) = ∫ x, g x * u x) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hg fun v hv hc => ?_
  have hc' : HasCompactSupport (ofRealCLM ∘ v) := hc.comp_left rfl
  let u := hc'.toSchwartzMap (ofRealCLM.contDiff.comp hv)
  simp only [Complex.real_smul, mul_comm (a := ((_ : ℝ) : ℂ))]
  exact h u

end Fourier

/-- The boundary value formula for the chamber sum, in the relative Euclidean measure. -/
private theorem integral_signed (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {ξ : relativeSpace R a} (hξ : OffWalls R a (dualParam R a ξ))
    (u : 𝓢(relativeSpace R a, ℂ)) :
    (∫ x : relativeSpace R a, cM R a (fun S Λ => exp (I * (Λ (Y S) : ℂ))) (dualParam R a x) * u x) =
      ∫ z, signed hR ha Y ξ z * phaseFourier u z := by
  obtain ⟨K, C, _, hdec⟩ := exists_phaseFourier_decay (V := relativeSpace R a)
    (Module.finrank ℝ (relativeSpace R a) + 1)
  have hformula := integral_cM_exp_eq_orthants hR ha hR ha Finset.Subset.rfl
    (fun S hS => ⟨S, hS, Finset.Subset.rfl⟩) Y (isFamily_exp_of_orthogonal hY) ξ hξ u (hdec u)
  rw [hformula, ← Finset.sum_coe_sort]
  simp only [signed, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [integral_cone]
    let b := chamberBasis hR ha P.property
    have hg : gramVolume (fun i => b i) = gramVolume (fun i : simpleRoots a P.val => ((i : a) : E)) := by
      rw [← gramVolume_subtype (relativeSpace R a) (fun i => b i)]
      exact congrArg gramVolume (funext fun i => chamberBasis_apply hR ha P.property i)
    rw [hg]
    congr 2
    refine setIntegral_congr_fun (measurableSet_orientedOrthant _) fun X _ => ?_
    rw [orthant_point_eq hR ha P.property (Finset.Subset.rfl : simpleRoots a P.val ⊆ _)]
    rfl
  · intro P _
    simp_rw [← Set.indicator_mul_left]
    exact ((integrable_phase u).const_mul _).indicator (cone_measurable _ _ _)

private theorem integral_body (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    (u : 𝓢(relativeSpace R a, ℂ)) :
    (∫ x : relativeSpace R a, cM R a (fun S Λ => exp (I * (Λ (Y S) : ℂ))) (dualParam R a x) * u x) =
      ∫ z in body R a Y, phaseFourier u z := by
  obtain ⟨ξ, hξ⟩ := (ae_offWalls ha).exists
  have hind : ∀ η : relativeSpace R a, OffWalls R a (dualParam R a η) →
      signed hR ha Y ξ =ᵐ[volume] signed hR ha Y η := by
    intro η hη
    refine ae_eq_tests (signed_locallyIntegrable hR ha Y ξ) (signed_locallyIntegrable hR ha Y η) ?_
    intro v
    obtain ⟨w, hw⟩ := phase_surjective v
    rw [← hw, ← integral_signed hR ha hY hξ, ← integral_signed hR ha hY hη]
  rw [integral_signed hR ha hY hξ, ← integral_indicator (compact_body Y).measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [signed_eq_indicator hR ha hY hξ hind] with z hz
  rw [hz, ← Set.indicator_mul_left]
  simp

section Compact
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Recover the value at zero from the Fourier test identity for a compact set. -/
private theorem value_zero {K : Set V} (hK : IsCompact K) {f : V → ℂ} (hf : Continuous f)
    (h : ∀ u : 𝓢(V, ℂ), (∫ x, f x * u x) = ∫ z in K, phaseFourier u z) :
    f 0 = (volume.real K : ℂ) := by
  let e : V → V → ℂ := fun x z => exp (I * (⟪x, z⟫ : ℂ))
  let g : V → ℂ := fun x => ∫ z in K, e x z
  have he : Continuous (Function.uncurry e) := by unfold Function.uncurry e; fun_prop
  have hg : Continuous g := continuous_parametric_integral_of_continuous he hK
  have heq : f = g := by
    refine (Continuous.ae_eq_iff_eq volume hf hg).mp
      (ae_eq_tests hf.locallyIntegrable hg.locallyIntegrable fun u => ?_)
    have hone : Integrable (fun _ : V => (1 : ℂ)) (volume.restrict K) :=
      integrableOn_const hK.measure_lt_top.ne
    have hi : Integrable (Function.uncurry fun x z => u x * e x z)
        (volume.prod (volume.restrict K)) := by
      have hmul := ((u.integrable (μ := volume)).mul_prod hone).mul_bdd he.aestronglyMeasurable
        (c := 1) (ae_of_all _ fun p => (Complex.norm_exp_I_mul_ofReal _).le)
      simp only [mul_one] at hmul
      exact hmul
    refine (h u).trans ((integral_integral_swap hi).symm.trans ?_)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact (integral_const_mul (u x) (e x)).trans (mul_comm _ _)
  rw [heq]
  simp [g, e, Complex.real_smul]

end Compact

private theorem regular_ae (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    ∀ᵐ x : relativeSpace R a, dualParam R a x ∈ weightRegular R a :=
  (ae_offWalls ha).mono fun _ hx _ hP => theta_ne_zero_of_offWalls hR ha Finset.Subset.rfl hP hx

private theorem regular_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y) :
    limUnder (𝓝[weightRegular R a] 0)
      (cM R a (fun S Λ => exp (I * (Λ (Y S) : ℂ)))) = (volume.real (body R a Y) : ℂ) := by
  let c : Finset E → StrongDual ℝ a → ℂ := fun S Λ => exp (I * (Λ (Y S) : ℂ))
  obtain ⟨f, hf, he⟩ := smoothExtension R a hR ha c (isFamily_exp_of_orthogonal hY)
  have h0 : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, ← dualParam_zero (R := R) (a := a)]
    exact continuous_dualParam.closure_preimage_subset (weightRegular R a)
      (Measure.dense_of_ae (regular_ae hR ha) 0)
  have ht : Tendsto (cM R a c) (𝓝[weightRegular R a] 0) (𝓝 (f 0)) := by
    refine (hf.continuous.continuousAt.continuousWithinAt.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Λ hΛ using he Λ hΛ
  refine ht.limUnder_eq.trans ?_
  rw [← dualParam_zero (R := R) (a := a)]
  refine value_zero (compact_body Y) (hf.continuous.comp continuous_dualParam) fun u => ?_
  rw [← integral_body hR ha hY u]
  refine integral_congr_ae ?_
  filter_upwards [regular_ae hR ha] with x hx using congrArg (· * u x) (he _ hx)

end Hull

/-- The regular spectral weight is Euclidean volume of the projected hull of negative heights. -/
theorem weightHull : WeightHullStatement.{u} := by
  intro E _ _ _ R a hR ha H hH
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have h := Hull.regular_limit hR ha hH
  simp only [Pi.neg_apply, map_neg, Complex.ofReal_neg, mul_neg] at h
  exact h

end Langlands.Endoscopy.Weighted
