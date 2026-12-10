import Langlands.Representation.RealReductive.InductionSmoothing
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.SmoothVectors
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

/-!
# Continuous vectors of the normalized induced representation

A continuous function `ψ : K → σ.Space` with the covariance `ψ(k m) = σ(m)⁻¹ ψ(k)` on `K ∩ M`
gives a vector `compactPictureVector ν hψ` of `normalizedInductionSpace P σ ν`, its class in
`L²(K, σ.Space)` (`toLp_mem_normalizedInductionSpace`). This module computes the action of `G`
and the Lie derivatives on these vectors in terms of the extension `F₀ = compactExtension σ ν ψ`
of `ψ` to `G` (Knapp 1986, Ch. VII, §1, printed pp. 168–169):

* `exists_forall_norm_sub_compactExtension_le`: `F₀` is a uniform limit on every compact subset
  of `G` of smooth vectors of the induced picture (the convolution argument of
  `toLp_mem_normalizedInductionSpace`, with `K` replaced by an arbitrary compact set);
* `normalizedInductionRep_compactPictureVector`: `g` maps the vector of `ψ` to the vector of
  `k ↦ F₀(g⁻¹ k)`, the left translation of the induced picture;
* `hasLieDerivativeFrechet_compactPictureVector`: if `t ↦ F₀(exp(t Y)⁻¹ h)` has derivative
  `F₁(h)` at `t = 0` for every `h ∈ G`, where `F₁` is the extension of a second continuous
  covariant `φ`, then the vector of `φ` is the Lie derivative along `Y` of the vector of `ψ`.

The last statement is proved by the mean value inequality along `t ↦ exp(t Y)⁻¹ k`, together
with the uniform continuity of `F₁` on `K`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Set

universe u v w

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

/-- **Uniform approximation on compact sets**: the extension to `G` of a continuous covariant
`ψ : K → σ.Space` is, on any compact `Q ⊆ G`, uniformly within `ε` of a smooth vector of the
induced picture. -/
theorem exists_forall_norm_sub_compactExtension_le {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) {Q : Set G} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : P.normalizedInductionSmooth σ ν, ∀ x ∈ Q,
      ‖F.1 x - P.compactExtension σ ν ψ x‖ ≤ ε := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ := R.locallyCompactSpace
  have _ := R.secondCountableTopology
  have _ := R.t2Space
  let μ : Measure G := Measure.haar
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  have _ := moduleNormedRing_completeSpace 𝔸
  let ι : G → 𝔸 := fun g => (R.toUnits g : 𝔸)
  have hι : ∀ g h, ι (g * h) = ι g * ι h := fun g h => by simp [ι]
  have hι1 : ι 1 = 1 := by simp [ι]
  have hιc : Continuous ι := Units.continuous_val.comp R.isEmbedding.continuous
  have hιe : IsEmbedding ι := Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding
  set F₀ := P.compactExtension σ ν ψ with hF₀def
  have hF₀ : Continuous F₀ := continuous_compactExtension hψ ψ.continuous
  -- uniform continuity of `F₀` on `Q`
  have hV : ∀ᶠ y in 𝓝 (1 : G), ∀ x ∈ Q, ‖F₀ (y⁻¹ * x) - F₀ x‖ < ε := by
    refine hQ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun p : G × G => ‖F₀ (p.1⁻¹ * p.2) - F₀ p.2‖ :=
      ((hF₀.comp (continuous_fst.inv.mul continuous_snd)).sub (hF₀.comp continuous_snd)).norm
    have h0 : ‖F₀ ((1 : G)⁻¹ * x) - F₀ x‖ < ε := by simpa using hε
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  rw [hιe.nhds_eq_comap, Filter.eventually_comap, hι1] at hV
  -- a smooth bump at `1 ∈ 𝔸`
  have hs : {b : 𝔸 | ∀ y, ι y = b → ∀ x ∈ Q, ‖F₀ (y⁻¹ * x) - F₀ x‖ < ε} ∩
      Metric.ball 1 (1 / 2) ∈ 𝓝 (1 : 𝔸) :=
    inter_mem hV (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨φ, hφs, hφc, hφd, hφr, hφ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  have hφ0 : ∀ a, 0 ≤ φ a := fun a => (hφr ⟨a, rfl⟩).1
  have hunit : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸) := by
    intro b hb
    have hb' : b ∈ Metric.ball (1 : 𝔸) 1 :=
      Metric.ball_subset_ball (by norm_num) (hφs hb).2
    have hu : IsUnit b := by
      by_contra h
      exact nonunits.subset_compl_ball h hb'
    exact ⟨hu.unit, hu.unit_spec⟩
  have hT : IsCompact (ι ⁻¹' tsupport φ) := R.isCompact_preimage_coe_toUnits hφc hunit
  set κ : G → ℝ := fun y => φ (ι y) with hκdef
  have hκc : Continuous κ := hφd.continuous.comp hιc
  have hκs : HasCompactSupport κ :=
    HasCompactSupport.intro hT fun y hy =>
      show φ (ι y) = 0 from image_eq_zero_of_notMem_tsupport hy
  have hκ0 : 0 ≤ κ := fun y => hφ0 _
  have hκ1 : κ 1 ≠ 0 := by
    show φ (ι 1) ≠ 0
    rw [hι1, hφ1]
    exact one_ne_zero
  have hcpos : 0 < ∫ y, κ y ∂μ :=
    hκc.integral_pos_of_hasCompactSupport_nonneg_nonzero hκs hκ0 hκ1
  set c := ∫ y, κ y ∂μ with hcdef
  -- the smoothing kernel and the smoothed function
  have hΘ : IsSmoothingKernel ι (fun p : 𝔸 × 𝔸 => c⁻¹ * φ (p.1 * p.2)) := by
    refine ⟨contDiff_const.mul (hφd.comp contDiff_mul), tsupport φ, isClosed_tsupport _, hT,
      fun p hp => ?_⟩
    exact subset_tsupport _ (right_ne_zero_of_mul hp)
  set F := kernelIntegral μ ι (fun p : 𝔸 × 𝔸 => c⁻¹ * φ (p.1 * p.2)) (fun z => F₀ z⁻¹)
    with hFdef
  have hFeq : ∀ g, F g = ∫ y, (c⁻¹ * κ y) • F₀ (y⁻¹ * g) ∂μ := fun g =>
    kernelIntegral_mul μ hι (fun a => c⁻¹ * φ a) F₀ g
  have hint : ∀ g, Integrable (fun y => (c⁻¹ * κ y) • F₀ (y⁻¹ * g)) μ := fun g =>
    ((continuous_const.mul hκc).smul (hF₀.comp (continuous_inv.mul continuous_const))
      ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hT fun y hy => by
        have h0 : φ (ι y) = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [κ, h0])
  have hcov : ∀ (g : G) (s : P.inducingSubgroup),
      F (g * s) = P.inducingRep σ ν s⁻¹ (F g) := by
    intro g s
    rw [hFeq, hFeq, ← (P.inducingRep σ ν s⁻¹).integral_comp_comm (hint g)]
    congr 1
    funext y
    rw [← mul_assoc, hF₀def, compactExtension_mul hψ, ContinuousLinearMap.map_smul_of_tower]
  have hγ : ∀ X : R.lieAlgebra, Continuous fun t : ℝ =>
      R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t) := fun X => by
    simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
    exact R.continuous_exp.comp (continuous_id.smul continuous_const)
  have hγx : ∀ (X : R.lieAlgebra) (t : ℝ),
      ι (R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t)) =
        NormedSpace.exp (t • (X : 𝔸)) := fun X t => by
    simp only [ι, RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply,
      RealReductiveGroup.coe_toUnits_exp]
    rfl
  have hsm : IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F :=
    isSmoothAlong_kernelIntegral μ hι hιc hΘ (hF₀.comp continuous_inv) _
      (fun X => (X : 𝔸)) hγ hγx
  have hFmem : F ∈ P.normalizedInductionSmooth σ ν :=
    P.mem_normalizedInductionSmooth_of_covariant σ ν hsm hcov
  refine ⟨⟨F, hFmem⟩, fun x hx => ?_⟩
  change ‖F x - F₀ x‖ ≤ ε
  rw [hFeq]
  refine norm_integral_smul_sub_le μ (κ := fun y => c⁻¹ * κ y)
    (fun y => mul_nonneg (inv_nonneg.mpr hcpos.le) (hκ0 y))
    ((hκc.integrable_of_hasCompactSupport hκs).const_mul _) ?_ (hint x) fun y hy => ?_
  · rw [integral_const_mul, inv_mul_cancel₀ hcpos.ne']
  · have hφy : φ (ι y) ≠ 0 := right_ne_zero_of_mul hy
    exact ((hφs (subset_tsupport _ hφy)).1 y rfl x hx).le

variable (ν) in
/-- The vector of `normalizedInductionSpace P σ ν` given by a continuous covariant function on
`K`: its class in `L²(K, σ.Space)`. -/
def compactPictureVector {ψ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ) :
    P.normalizedInductionSpace σ ν :=
  ⟨ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ, P.toLp_mem_normalizedInductionSpace σ ν hψ⟩

theorem coe_compactPictureVector {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) :
    (P.compactPictureVector ν hψ : Lp σ.Space 2 R.maximalCompactHaar) =
      ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ :=
  rfl

/-- Equal functions give equal vectors. -/
theorem compactPictureVector_congr {ψ₁ ψ₂ : C(R.maximalCompact, σ.Space)} (h : ψ₁ = ψ₂)
    (h₁ : P.IsCompactCovariant σ ψ₁) (h₂ : P.IsCompactCovariant σ ψ₂) :
    P.compactPictureVector ν h₁ = P.compactPictureVector ν h₂ := by
  subst h
  rfl

/-- The vector of `ψ` is represented by `ψ` almost everywhere on `K`. -/
theorem coeFn_compactPictureVector {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) :
    ⇑(P.compactPictureVector ν hψ : Lp σ.Space 2 R.maximalCompactHaar)
      =ᵐ[R.maximalCompactHaar] ψ :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) ψ

/-- The class in `L²(K)` of a continuous function has norm at most its sup norm (`K` has
total mass one). -/
theorem norm_toLp_maximalCompactHaar_le (f : C(R.maximalCompact, σ.Space)) :
    ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ f‖ ≤ ‖f‖ := by
  have hnorm : ‖(ContinuousMap.toLp 2 R.maximalCompactHaar ℂ :
      C(R.maximalCompact, σ.Space) →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar)‖ ≤ 1 :=
    (ContinuousMap.toLp_norm_le R.maximalCompactHaar).trans (by simp [measureUnivNNReal])
  calc ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ f‖
      ≤ ‖(ContinuousMap.toLp 2 R.maximalCompactHaar ℂ :
          C(R.maximalCompact, σ.Space) →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar)‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- The distance from a smooth vector to the vector of `ψ` is at most the sup distance on `K`. -/
theorem norm_embed_sub_compactPictureVector_le (F : P.normalizedInductionSmooth σ ν)
    {ψ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k : R.maximalCompact, ‖F.1 k - ψ k‖ ≤ ε) :
    ‖P.normalizedInductionEmbed σ ν F - P.compactPictureVector ν hψ‖ ≤ ε := by
  have hsup : ‖P.normalizedInductionCompactRestriction σ ν F - ψ‖ ≤ ε :=
    (ContinuousMap.norm_le _ hε).mpr fun k => h k
  calc ‖P.normalizedInductionEmbed σ ν F - P.compactPictureVector ν hψ‖
      = ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
          (P.normalizedInductionCompactRestriction σ ν F - ψ)‖ := by
        rw [map_sub]
        rfl
    _ ≤ ‖P.normalizedInductionCompactRestriction σ ν F - ψ‖ :=
        norm_toLp_maximalCompactHaar_le _
    _ ≤ ε := hsup

variable (ν) in
/-- The left translate `k ↦ F₀(g⁻¹ k)` on `K` of the extension `F₀` of `ψ` to `G`. -/
def compactTranslate (g : G) {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) : C(R.maximalCompact, σ.Space) :=
  ⟨fun k => P.compactExtension σ ν ψ (g⁻¹ * k),
    (continuous_compactExtension hψ ψ.continuous).comp
      (continuous_const.mul continuous_subtype_val)⟩

theorem compactTranslate_apply (g : G) {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) (k : R.maximalCompact) :
    P.compactTranslate ν g hψ k = P.compactExtension σ ν ψ (g⁻¹ * k) :=
  rfl

/-- The translate by an element of `K` is the translate on `K`. -/
theorem compactTranslate_apply_compact (k₀ : R.maximalCompact)
    {ψ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ) (k : R.maximalCompact) :
    P.compactTranslate ν (k₀ : G) hψ k = ψ (k₀⁻¹ * k) :=
  compactExtension_apply_compact hψ (k₀⁻¹ * k)

theorem isCompactCovariant_compactTranslate (g : G) {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) : P.IsCompactCovariant σ (P.compactTranslate ν g hψ) := by
  intro k m hk hm
  have hmS : m ∈ P.inducingSubgroup := P.leviSubgroup_le_inducingSubgroup hm.1
  have h := compactExtension_mul (ν := ν) hψ (g⁻¹ * k) ⟨m, hmS⟩
  have hrep : P.inducingRep σ ν (⟨m, hmS⟩ : P.inducingSubgroup)⁻¹ = σ.action ⟨m, hm⟩⁻¹ :=
    P.inducingRep_of_mem σ ν (m := ⟨m⁻¹, P.inducingSubgroup.inv_mem hmS⟩)
      (P.zeroLeviSubgroup.inv_mem hm)
  rw [hrep] at h
  show P.compactExtension σ ν ψ (g⁻¹ * ((k : G) * m)) = _
  rw [← mul_assoc]
  exact h

/-- **The action on continuous vectors**: `g` maps the vector of `ψ` to the vector of
`k ↦ F₀(g⁻¹ k)`. -/
theorem normalizedInductionRep_compactPictureVector (g : G) {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) :
    P.normalizedInductionRep σ ν g (P.compactPictureVector ν hψ) =
      P.compactPictureVector ν (P.isCompactCovariant_compactTranslate (ν := ν) g hψ) := by
  have hK : IsCompact (R.maximalCompact : Set G) := R.isMaximalCompact.1
  set A := P.normalizedInductionRep σ ν g with hA
  refine eq_of_forall_dist_le fun δ hδ => ?_
  set ε := δ / (‖A‖ + 1) with hεdef
  have hA1 : 0 < ‖A‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hA1
  have hεδ : (‖A‖ + 1) * ε = δ := mul_div_cancel₀ δ hA1.ne'
  obtain ⟨F, hF⟩ := exists_forall_norm_sub_compactExtension_le (ν := ν) hψ
    (hK.union (hK.image (continuous_const.mul continuous_id : Continuous fun x : G => g⁻¹ * x))) hε
  have h1 : ‖P.normalizedInductionEmbed σ ν F - P.compactPictureVector ν hψ‖ ≤ ε := by
    refine norm_embed_sub_compactPictureVector_le F hψ hε.le fun k => ?_
    have h := hF k (Or.inl k.2)
    rwa [compactExtension_apply_compact hψ k] at h
  have h2 : ‖P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F) -
      P.compactPictureVector ν (P.isCompactCovariant_compactTranslate g hψ)‖ ≤ ε :=
    norm_embed_sub_compactPictureVector_le _ _ hε.le fun k =>
      hF (g⁻¹ * k) (Or.inr ⟨k, k.2, rfl⟩)
  have he : A (P.normalizedInductionEmbed σ ν F) =
      P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F) :=
    P.normalizedInductionRep_embed σ ν g F
  calc dist (A (P.compactPictureVector ν hψ))
        (P.compactPictureVector ν (P.isCompactCovariant_compactTranslate g hψ))
      ≤ dist (A (P.compactPictureVector ν hψ)) (A (P.normalizedInductionEmbed σ ν F)) +
          dist (A (P.normalizedInductionEmbed σ ν F))
            (P.compactPictureVector ν (P.isCompactCovariant_compactTranslate g hψ)) :=
        dist_triangle _ _ _
    _ ≤ ‖A‖ * ε + ε := by
        refine add_le_add ?_ ?_
        · rw [dist_eq_norm, ← map_sub]
          refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_sub_rev]
          exact h1
        · rw [dist_eq_norm, he]
          exact h2
    _ = δ := by rw [← hεδ]; ring

/-- The difference quotients of `t ↦ F₀(exp(t Y)⁻¹ k)` converge to `F₁(k)` uniformly on `K`,
when `F₁` is the derivative at `t = 0` at every point of `G`. -/
theorem exists_forall_norm_smul_sub_compactExtension_le (Y : R.lieAlgebra)
    {ψ φ : C(R.maximalCompact, σ.Space)} (hφ : P.IsCompactCovariant σ φ)
    (hd : ∀ h : G, HasDerivAt (fun t : ℝ => P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * h))
      (P.compactExtension σ ν φ h) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ k ∈ (R.maximalCompact : Set G),
      ‖t⁻¹ • (P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * k) - P.compactExtension σ ν ψ k) -
        P.compactExtension σ ν φ k‖ ≤ ε := by
  have hK : IsCompact (R.maximalCompact : Set G) := R.isMaximalCompact.1
  have hF₁c : Continuous (P.compactExtension σ ν φ) := continuous_compactExtension hφ φ.continuous
  have hac : Continuous fun t : ℝ => R.exp (t • Y) :=
    R.continuous_exp.comp (continuous_id.smul continuous_const)
  -- the derivative at every time
  have hds : ∀ (h : G) (s : ℝ), HasDerivAt
      (fun t : ℝ => P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * h))
      (P.compactExtension σ ν φ ((R.exp (s • Y))⁻¹ * h)) s := by
    intro h s
    have h1 : HasDerivAt
        (fun t : ℝ => P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * ((R.exp (s • Y))⁻¹ * h)))
        (P.compactExtension σ ν φ ((R.exp (s • Y))⁻¹ * h)) (s - s) := by
      rw [sub_self]
      exact hd _
    refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have hst : R.exp (s • Y) * R.exp ((t - s) • Y) = R.exp (t • Y) := by
      rw [← R.exp_add_smul]
      congr 2
      ring
    show P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * h) =
      P.compactExtension σ ν ψ ((R.exp ((t - s) • Y))⁻¹ * ((R.exp (s • Y))⁻¹ * h))
    rw [← mul_assoc, ← mul_inv_rev, hst]
  -- uniform continuity of `F₁` on `K` along `t ↦ exp(t Y)⁻¹`
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ (R.maximalCompact : Set G),
      ‖P.compactExtension σ ν φ ((R.exp (s • Y))⁻¹ * k) - P.compactExtension σ ν φ k‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun k _ => ?_
    have hc : Continuous fun p : ℝ × G =>
        ‖P.compactExtension σ ν φ ((R.exp (p.1 • Y))⁻¹ * p.2) - P.compactExtension σ ν φ p.2‖ :=
      ((hF₁c.comp ((hac.comp continuous_fst).inv.mul continuous_snd)).sub
        (hF₁c.comp continuous_snd)).norm
    have h0 : ‖P.compactExtension σ ν φ ((R.exp ((0 : ℝ) • Y))⁻¹ * k) -
        P.compactExtension σ ν φ k‖ < ε := by
      simpa using hε
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun t ht htδ k hk => ?_⟩
  -- the mean value inequality for `e(s) = F₀(exp(s Y)⁻¹ k) - s F₁(k)` on `(-δ, δ)`
  have hde : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivWithinAt
      (fun s : ℝ => P.compactExtension σ ν ψ ((R.exp (s • Y))⁻¹ * k) -
        s • P.compactExtension σ ν φ k)
      (P.compactExtension σ ν φ ((R.exp (s • Y))⁻¹ * k) - P.compactExtension σ ν φ k)
      (Metric.ball 0 δ) s := by
    intro s _
    have h := (hds k s).sub ((hasDerivAt_id s).smul_const (P.compactExtension σ ν φ k))
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have hbd : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      ‖P.compactExtension σ ν φ ((R.exp (s • Y))⁻¹ * k) - P.compactExtension σ ν φ k‖ ≤ ε :=
    fun s hs => (hδs hs k hk).le
  have htb : t ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
  have hmvt := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hde hbd
    (Metric.mem_ball_self hδ) htb
  simp only [zero_smul, RealReductiveGroup.exp_zero, inv_one, one_mul, sub_zero,
    Real.norm_eq_abs] at hmvt
  have he : t⁻¹ • (P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * k) -
      P.compactExtension σ ν ψ k) - P.compactExtension σ ν φ k =
      t⁻¹ • (P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * k) -
        t • P.compactExtension σ ν φ k - P.compactExtension σ ν ψ k) := by
    rw [sub_right_comm, smul_sub _ (_ - _), smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos : 0 < |t| := abs_pos.mpr ht
  calc |t|⁻¹ * ‖P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * k) -
        t • P.compactExtension σ ν φ k - P.compactExtension σ ν ψ k‖
      ≤ |t|⁻¹ * (ε * |t|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hpos.le)
    _ = ε := by field_simp

/-- **Lie derivatives of continuous vectors**: if `t ↦ F₀(exp(t Y)⁻¹ h)` has derivative `F₁(h)`
at `t = 0` for every `h ∈ G`, where `F₀` and `F₁` are the extensions of the continuous covariant
functions `ψ` and `φ`, then the vector of `φ` is the Lie derivative along `Y` of the vector of
`ψ` in the normalized induced representation. -/
theorem hasLieDerivativeFrechet_compactPictureVector (Y : R.lieAlgebra)
    {ψ φ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ)
    (hφ : P.IsCompactCovariant σ φ)
    (hd : ∀ h : G, HasDerivAt (fun t : ℝ => P.compactExtension σ ν ψ ((R.exp (t • Y))⁻¹ * h))
      (P.compactExtension σ ν φ h) 0) :
    HasLieDerivativeFrechet R (P.normalizedInduction σ ν).toFrechet Y
      (P.compactPictureVector ν hψ) (P.compactPictureVector ν hφ) := by
  have key : Tendsto (fun t : ℝ => t⁻¹ • (P.normalizedInductionRep σ ν (R.exp (t • Y))
      (P.compactPictureVector ν hψ) - P.compactPictureVector ν hψ)) (𝓝[≠] 0)
    (𝓝 (P.compactPictureVector ν hφ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδt⟩ :=
      exists_forall_norm_smul_sub_compactExtension_le Y hφ hd (half_pos hε)
    refine ⟨δ, hδ, fun t ht htδ => ?_⟩
    have ht0 : t ≠ 0 := ht
    rw [Real.dist_eq, sub_zero] at htδ
    rw [dist_eq_norm]
    have hcoe : ((t⁻¹ • (P.normalizedInductionRep σ ν (R.exp (t • Y))
        (P.compactPictureVector ν hψ) - P.compactPictureVector ν hψ) -
          P.compactPictureVector ν hφ : P.normalizedInductionSpace σ ν) :
            Lp σ.Space 2 R.maximalCompactHaar) =
        ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
          (((t⁻¹ : ℝ) : ℂ) • (P.compactTranslate ν (R.exp (t • Y)) hψ - ψ) - φ) := by
      rw [normalizedInductionRep_compactPictureVector, map_sub, map_smul, map_sub]
      rfl
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    calc ‖t⁻¹ • (P.normalizedInductionRep σ ν (R.exp (t • Y)) (P.compactPictureVector ν hψ) -
          P.compactPictureVector ν hψ) - P.compactPictureVector ν hφ‖
        = ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
            (((t⁻¹ : ℝ) : ℂ) • (P.compactTranslate ν (R.exp (t • Y)) hψ - ψ) - φ)‖ := by
          rw [← hcoe]
          rfl
      _ ≤ ‖((t⁻¹ : ℝ) : ℂ) • (P.compactTranslate ν (R.exp (t • Y)) hψ - ψ) - φ‖ :=
          norm_toLp_maximalCompactHaar_le _
      _ ≤ ε / 2 := by
          refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun k => ?_
          have h := hδt t ht0 htδ k k.2
          rw [compactExtension_apply_compact hψ k, compactExtension_apply_compact hφ k,
            RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
          exact h
  exact key

end ParabolicPair

end Langlands.RealReductive
