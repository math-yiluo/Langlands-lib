import Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationReduction
import Langlands.Covering.CentralCoverUniformGrowthEvaluation
import Langlands.Analysis.SeveralComplex.UniformSliceDivision
import Langlands.Global.AdelicRepresentationHeightPropernessProof
import Langlands.Global.AdelesSecondCountable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cuspidal components of Kazhdan–Patterson Eisenstein jets, from two inputs

This module states `KPEisensteinSeriesCuspidalComponentStatement` (the non-Borel cuspidal
components of the Kazhdan–Patterson Eisenstein series vanish in the range of absolute
convergence) and proves that together with `KPCoverFrechetContinuationStatement` it implies
`KPEisensteinJetCuspidalComponentStatement`.

See the paired Markdown.
-/

noncomputable section

universe u v w

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis.Meromorphic

section Propagation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A local scalar numerator of `ψ` on `W`: `W` is a connected open set, `q` and `Φ` are
holomorphic on `W`, `q` does not vanish identically on `W`, and `q ψ = Φ` on `W ∩ S` for an open
set `S` dense in `W`. -/
def IsLocalNumeratorChart (ψ : E → ℂ) (W : Set E) (q Φ : E → ℂ) (S : Set E) : Prop :=
  IsOpen W ∧ IsPreconnected W ∧ DifferentiableOn ℂ q W ∧ (∃ s ∈ W, q s ≠ 0) ∧
    DifferentiableOn ℂ Φ W ∧ IsOpen S ∧ W ⊆ closure S ∧ ∀ s ∈ W ∩ S, q s * ψ s = Φ s

variable {ψ : E → ℂ}

/-- If `ψ` vanishes on a nonempty open subset of the domain of a local numerator, the numerator
vanishes on its whole domain. -/
private theorem IsLocalNumeratorChart.eqOn_zero_of_vanish {W : Set E} {q Φ : E → ℂ} {S : Set E}
    (hc : IsLocalNumeratorChart ψ W q Φ S) {V : Set E} (hVo : IsOpen V) (hVne : V.Nonempty)
    (hVW : V ⊆ W) (hψ : ∀ s ∈ V, ψ s = 0) : ∀ s ∈ W, Φ s = 0 := by
  obtain ⟨hWo, hWc, -, -, hΦ, hSo, hWS, heq⟩ := hc
  obtain ⟨s₀, hs₀⟩ := hVne
  obtain ⟨y, hyV, hyS⟩ := _root_.mem_closure_iff.mp (hWS (hVW hs₀)) V hVo hs₀
  have h0 : Φ =ᶠ[𝓝 y] 0 := by
    filter_upwards [(hVo.inter hSo).mem_nhds ⟨hyV, hyS⟩] with z hz
    rw [← heq z ⟨hVW hz.1, hz.2⟩, hψ z hz.1, mul_zero, Pi.zero_apply]
  exact eqOn_zero_of_differentiableOn_of_eventuallyEq_zero hWo hWc hΦ (hVW hyV) h0

/-- If a local numerator vanishes on its domain, `ψ` vanishes on a nonempty open subset of every
nonempty open subset of that domain. -/
private theorem IsLocalNumeratorChart.exists_vanish {W : Set E} {q Φ : E → ℂ} {S : Set E}
    (hc : IsLocalNumeratorChart ψ W q Φ S) (hΦ0 : ∀ s ∈ W, Φ s = 0) {V : Set E} (hVo : IsOpen V)
    (hVne : V.Nonempty) (hVW : V ⊆ W) :
    ∃ V' : Set E, IsOpen V' ∧ V'.Nonempty ∧ V' ⊆ V ∧ ∀ s ∈ V', ψ s = 0 := by
  obtain ⟨hWo, hWc, hq, hqne, -, hSo, hWS, heq⟩ := hc
  obtain ⟨s₀, hs₀⟩ := hVne
  obtain ⟨y, hyV, hyS⟩ := _root_.mem_closure_iff.mp (hWS (hVW hs₀)) V hVo hs₀
  obtain ⟨w', hw', hqw'⟩ := exists_ne_zero_of_differentiableOn hWo hWc hq hqne (hVo.inter hSo)
    (inter_subset_left.trans hVW) ⟨y, hyV, hyS⟩
  refine ⟨(V ∩ S) ∩ (W ∩ q ⁻¹' {0}ᶜ), (hVo.inter hSo).inter
    (hq.continuousOn.isOpen_inter_preimage hWo isOpen_compl_singleton),
    ⟨w', hw', hVW hw'.1, hqw'⟩, fun z hz => hz.1.1, fun z hz => ?_⟩
  have h1 := heq z ⟨hz.2.1, hz.1.2⟩
  rw [hΦ0 z hz.2.1] at h1
  exact (mul_eq_zero.mp h1).resolve_left hz.2.2

/-- Two local numerators whose domains meet vanish together. -/
private theorem IsLocalNumeratorChart.eqOn_zero_of_inter {W₁ W₂ : Set E} {q₁ Φ₁ q₂ Φ₂ : E → ℂ}
    {S₁ S₂ : Set E} (hc₁ : IsLocalNumeratorChart ψ W₁ q₁ Φ₁ S₁)
    (hc₂ : IsLocalNumeratorChart ψ W₂ q₂ Φ₂ S₂) (hne : (W₁ ∩ W₂).Nonempty)
    (hΦ₁ : ∀ s ∈ W₁, Φ₁ s = 0) : ∀ s ∈ W₂, Φ₂ s = 0 := by
  obtain ⟨V', hV'o, hV'ne, hV'W, hψ⟩ :=
    hc₁.exists_vanish hΦ₁ (hc₁.1.inter hc₂.1) hne inter_subset_left
  exact hc₂.eqOn_zero_of_vanish hV'o hV'ne (hV'W.trans inter_subset_right) hψ

/-- **Propagation of vanishing through local numerators.** Suppose every point of `E` lies in the
domain of some local numerator of `ψ`, and `ψ` vanishes on a nonempty open set. Then every local
numerator of `ψ` vanishes on its whole domain. -/
theorem IsLocalNumeratorChart.eqOn_zero
    (hcov : ∀ t : E, ∃ (W : Set E) (q Φ : E → ℂ) (S : Set E),
      t ∈ W ∧ IsLocalNumeratorChart ψ W q Φ S)
    {O : Set E} (hO : IsOpen O) (hOne : O.Nonempty) (hψO : ∀ s ∈ O, ψ s = 0)
    {W : Set E} {q Φ : E → ℂ} {S : Set E} (hc : IsLocalNumeratorChart ψ W q Φ S) :
    ∀ s ∈ W, Φ s = 0 := by
  let Z : Set E := {t | ∀ (W' : Set E) (q' Φ' : E → ℂ) (S' : Set E), t ∈ W' →
    IsLocalNumeratorChart ψ W' q' Φ' S' → ∀ s ∈ W', Φ' s = 0}
  have hZo : IsOpen Z := by
    refine isOpen_iff_forall_mem_open.mpr fun t ht => ?_
    obtain ⟨W₁, q₁, Φ₁, S₁, htW₁, hc₁⟩ := hcov t
    have hΦ₁ := ht W₁ q₁ Φ₁ S₁ htW₁ hc₁
    refine ⟨W₁, fun t' ht' W' q' Φ' S' ht'W' hc' => ?_, hc₁.1, htW₁⟩
    exact hc₁.eqOn_zero_of_inter hc' ⟨t', ht', ht'W'⟩ hΦ₁
  have hZc : IsOpen Zᶜ := by
    refine isOpen_iff_forall_mem_open.mpr fun t ht => ?_
    simp only [Z, mem_compl_iff, mem_ofPred_eq, not_forall] at ht
    obtain ⟨W₁, q₁, Φ₁, S₁, htW₁, hc₁, hnot⟩ := ht
    obtain ⟨s₁, hs₁, hne₁⟩ := hnot
    refine ⟨W₁, fun t' ht' ht'Z => hne₁ ?_, hc₁.1, htW₁⟩
    obtain ⟨W₂, q₂, Φ₂, S₂, ht'W₂, hc₂⟩ := hcov t'
    exact (hc₂.eqOn_zero_of_inter hc₁ ⟨t', ht'W₂, ht'⟩ (ht'Z W₂ q₂ Φ₂ S₂ ht'W₂ hc₂)) s₁ hs₁
  have hZne : (univ ∩ Z).Nonempty := by
    obtain ⟨t, htO⟩ := hOne
    refine ⟨t, trivial, fun W' q' Φ' S' htW' hc' => ?_⟩
    exact hc'.eqOn_zero_of_vanish (hO.inter hc'.1) ⟨t, htO, htW'⟩ inter_subset_right
      fun s hs => hψO s hs.1
  have hZ : univ ⊆ Z :=
    (convex_univ : Convex ℝ (univ : Set E)).isPreconnected.subset_isClopen
      ⟨isOpen_compl_iff.mp hZc, hZo⟩ hZne
  intro s hs
  exact hZ (mem_univ s) W q Φ S hs hc s hs

end Propagation

section CauchyFubini

/-- **Line jets under an integral.** Let `h t x` be holomorphic in `t` on the closed disc of radius
`ρ > 0` about `0` for every `x`, strongly measurable in `x` for `t` on the boundary circle, and
dominated there by an integrable function `b` after multiplication by a strongly measurable `θ`.
If `∫ h t x θ x dμ(x) = 0` for every `t` on the circle, then the `j`-th derivative at `0`
integrates to zero against `θ`. The proof writes the derivative by the Cauchy integral formula and
exchanges the two integrals. -/
theorem integral_iteratedDeriv_mul_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {θ : X → ℂ} (hθ : StronglyMeasurable θ) {b : X → ℝ} (hb : Integrable b μ)
    {h : ℂ → X → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ x, DifferentiableOn ℂ (fun t => h t x) (closedBall 0 ρ))
    (hm : ∀ t ∈ sphere (0 : ℂ) ρ, StronglyMeasurable (h t))
    (hbd : ∀ t ∈ sphere (0 : ℂ) ρ, ∀ x, ‖h t x * θ x‖ ≤ b x)
    (hz : ∀ t ∈ sphere (0 : ℂ) ρ, ∫ x, h t x * θ x ∂μ = 0) (j : ℕ) :
    ∫ x, iteratedDeriv j (fun t => h t x) 0 * θ x ∂μ = 0 := by
  classical
  have hfin := hb.aefinStronglyMeasurable
  set T := hfin.sigmaFiniteSet with hT_def
  have hT : MeasurableSet T := hfin.measurableSet
  have : SigmaFinite (μ.restrict T) := hfin.sigmaFinite_restrict
  have hb0 : ∀ᵐ x ∂μ, x ∉ T → b x = 0 := by
    have h0 := hfin.ae_eq_zero_compl
    rw [EventuallyEq, ae_restrict_iff' hT.compl] at h0
    filter_upwards [h0] with x hx hxT using hx hxT
  have hres : ∀ f : X → ℂ, (∀ x, b x = 0 → f x = 0) → ∫ x in T, f x ∂μ = ∫ x, f x ∂μ :=
    fun f hf => setIntegral_eq_integral_of_ae_compl_eq_zero
      (by filter_upwards [hb0] with x hx hxT using hf x (hx hxT))
  have hsph : ∀ s : ℝ, circleMap 0 ρ s ∈ sphere (0 : ℂ) ρ := fun s => circleMap_mem_sphere 0 hρ.le s
  have hderiv : deriv (circleMap 0 ρ) = fun s => circleMap 0 ρ s * Complex.I :=
    funext (deriv_circleMap 0 ρ)
  set c : ℝ → ℂ := fun s => deriv (circleMap 0 ρ) s * (1 / (circleMap 0 ρ s - 0) ^ (j + 1))
    with hc_def
  set Fs : ℝ → X → ℂ := fun s x => c s * (h (circleMap 0 ρ s) x * θ x) with hFs_def
  -- The Cauchy integral formula for the `j`-th derivative, multiplied by `θ x`.
  have hcauchy : ∀ x, iteratedDeriv j (fun t => h t x) 0 * θ x =
      ((j.factorial : ℂ) / (2 * Real.pi * Complex.I)) * ∫ s in (0 : ℝ)..2 * Real.pi, Fs s x := by
    intro x
    have hC := (hd x).circleIntegral_one_div_sub_center_pow_smul hρ j
    rw [circleIntegral] at hC
    have hint : (∫ s in (0 : ℝ)..2 * Real.pi, Fs s x) =
        (∫ s in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 ρ) s •
          ((1 / (circleMap 0 ρ s - 0) ^ (j + 1)) • h (circleMap 0 ρ s) x)) * θ x := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [Fs, c, smul_eq_mul]
      ring
    rw [hint, hC, smul_eq_mul]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  -- Integrability on the product of the circle and the σ-finite part of the support.
  set Cc : ℝ := |ρ| * (1 / |ρ| ^ (j + 1)) with hCc_def
  have hCc0 : 0 ≤ Cc := by positivity
  have hcnorm : ∀ s, ‖c s‖ = Cc := by
    intro s
    simp only [c, hderiv, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, norm_div,
      norm_one, norm_pow, sub_zero, Cc]
  have hcircle : ∀ s, circleMap 0 ρ s - 0 ≠ 0 := fun s => by
    rw [sub_zero]; exact circleMap_ne_center hρ.ne'
  have hc_cont : Continuous c := by
    simp only [c, hderiv]
    refine ((continuous_circleMap 0 ρ).mul continuous_const).mul ?_
    exact continuous_const.div (((continuous_circleMap 0 ρ).sub continuous_const).pow _)
      fun s => pow_ne_zero _ (hcircle s)
  have hmeas : StronglyMeasurable (Function.uncurry Fs) := by
    have h1 : StronglyMeasurable (Function.uncurry fun (s : ℝ) (x : X) => h (circleMap 0 ρ s) x) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun x => (hd x).continuousOn.comp_continuous (continuous_circleMap 0 ρ)
          fun s => sphere_subset_closedBall (hsph s))
        (fun s => hm _ (hsph s))
    have h2 : StronglyMeasurable fun p : ℝ × X => c p.1 :=
      hc_cont.stronglyMeasurable.comp_measurable measurable_fst
    have h3 : StronglyMeasurable fun p : ℝ × X => θ p.2 := hθ.comp_measurable measurable_snd
    exact h2.mul (h1.mul h3)
  have hFint : Integrable (Function.uncurry Fs)
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (μ.restrict T)) := by
    have hconst : Integrable (fun _ : ℝ => Cc) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
      intervalIntegrable_iff.mp intervalIntegrable_const
    refine Integrable.mono' (hconst.mul_prod hb.restrict) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    change ‖c p.1 * (h (circleMap 0 ρ p.1) p.2 * θ p.2)‖ ≤ Cc * b p.2
    rw [norm_mul, hcnorm]
    exact mul_le_mul_of_nonneg_left (hbd _ (hsph p.1) p.2) hCc0
  -- Each slice of the integrand vanishes where `b` does.
  have hFs0 : ∀ x, b x = 0 → ∀ s, Fs s x = 0 := by
    intro x hx s
    have := hbd _ (hsph s) x
    rw [hx] at this
    simp only [Fs, norm_le_zero_iff.mp this, mul_zero]
  calc ∫ x, iteratedDeriv j (fun t => h t x) 0 * θ x ∂μ
      = ∫ x in T, iteratedDeriv j (fun t => h t x) 0 * θ x ∂μ := by
        refine (hres _ fun x hx => ?_).symm
        rw [hcauchy x, intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))
          (fun s _ => hFs0 x hx s), intervalIntegral.integral_zero, mul_zero]
    _ = ∫ x in T, ((j.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
          (∫ s in (0 : ℝ)..2 * Real.pi, Fs s x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact hcauchy x
    _ = ((j.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
          ∫ x in T, (∫ s in (0 : ℝ)..2 * Real.pi, Fs s x) ∂μ := integral_const_mul _ _
    _ = ((j.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
          ∫ s in (0 : ℝ)..2 * Real.pi, (∫ x in T, Fs s x ∂μ) := by
        rw [intervalIntegral_integral_swap hFint]
    _ = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_,
          intervalIntegral.integral_zero, mul_zero]
        intro s _
        change ∫ x in T, c s * (h (circleMap 0 ρ s) x * θ x) ∂μ = 0
        rw [integral_const_mul, hres _ fun x hx => ?_, hz _ (hsph s), mul_zero]
        have := hbd _ (hsph s) x
        rw [hx] at this
        exact norm_le_zero_iff.mp this

end CauchyFubini

end Langlands.Analysis.Meromorphic

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Covering.CentralCover

open Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
  (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

/-- **Integration against a weighted integrable function.** Let `θ` be an a.e. strongly measurable
function on the covering with `∫ ‖π e‖^R |θ(e)| dμ(e) < ∞`. Then `f ↦ ∫ f(e) θ(e) dμ(e)` is a
continuous linear form on the Fréchet space of uniform moderate growth with exponent `R`. -/
theorem exists_integralPairingCLM [MeasurableSpace E] [OpensMeasurableSpace E]
    (hπ : IsCoveringMap π) {vol : Measure E} {θ : E → ℂ} (hθ : AEStronglyMeasurable θ vol)
    (hfin : ∫⁻ e, ENNReal.ofReal (growthWeight rho π R e) * ‖θ e‖ₑ ∂vol < ∞) :
    ∃ Λ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
      ∀ x, Λ x = ∫ e, UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L x e *
        θ e ∂vol := by
  set T := weightedOneCLM hsmooth hcalc rho π σ hN hrho R L
  set toF := UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
  set J := ∫⁻ e, ENNReal.ofReal (growthWeight rho π R e) * ‖θ e‖ₑ ∂vol
  have hpt : ∀ x e, ‖toF x e‖ ≤ ‖T x‖ * growthWeight rho π R e := by
    intro x e
    have hw := growthWeight_pos rho π hN R e
    have h1 : ‖T x e‖ ≤ ‖T x‖ := lp.norm_apply_le_norm (by simp) _ e
    rw [weightedOneCLM_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw, ← div_eq_mul_inv, div_le_iff₀ hw] at h1
    exact h1
  have hcont : ∀ x, Continuous (toF x) := fun x =>
    (x : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.1
  have hle : ∀ x, ∫⁻ e, ‖toF x e * θ e‖ₑ ∂vol ≤ ENNReal.ofReal ‖T x‖ * J := by
    intro x
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun e => ?_
    rw [enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm]
    gcongr
    exact hpt x e
  have hint : ∀ x, Integrable (fun e => toF x e * θ e) vol := fun x =>
    ⟨(hcont x).aestronglyMeasurable.mul hθ, (hle x).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩
  have := UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc rho π σ hN hrho R L hπ
  let Λl : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∫ e, toF x e * θ e ∂vol
      map_add' := fun x y => by
        simp only [toF, UniformGrowthFrechetSpace.toFun_add, Pi.add_apply, add_mul]
        exact integral_add (hint x) (hint y)
      map_smul' := fun a x => by
        simp only [toF, UniformGrowthFrechetSpace.toFun_smul, Pi.smul_apply, smul_eq_mul,
          mul_assoc, RingHom.id_apply]
        exact integral_const_mul a _ }
  have hbound : ∀ x, ‖Λl x‖ ≤ ‖T x‖ * J.toReal := by
    intro x
    refine (norm_integral_le_lintegral_norm _).trans ?_
    simp_rw [ofReal_norm]
    calc (∫⁻ e, ‖toF x e * θ e‖ₑ ∂vol).toReal ≤ (ENNReal.ofReal ‖T x‖ * J).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (hle x)
      _ = ‖T x‖ * J.toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
  refine ⟨⟨Λl, continuous_of_continuousAt_zero Λl ?_⟩, fun x => rfl⟩
  rw [ContinuousAt, map_zero]
  refine squeeze_zero_norm hbound ?_
  have hc : Continuous fun x => ‖T x‖ * J.toReal :=
    (continuous_norm.comp T.continuous).mul continuous_const
  simpa using hc.tendsto 0

end Langlands.Covering.CentralCover

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open AlgebraicGeometry
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

/-- Vanishing of the non-Borel cuspidal components of the Kazhdan–Patterson Eisenstein series in
the range of absolute convergence. This is derived from the Bruhat decomposition calculation of
Mœglin–Waldspurger II.1.7, extended to smooth finite-level sections on the whole strict
convergence chamber and to the weighted continuous test functions of
`KPHasVanishingCuspidalComponent`; the paired Markdown gives the argument. Let `ω` be a
quasicharacter of
`H̃_{n,𝔸} Z̃_𝔸` with real exponent `λ` as in Kazhdan–Patterson, `f ∈ 𝓕₀(ω)`, and `F` a flat family
through `f`. If `λ + Re ν - ρ` lies in the open dominant chamber, then the cuspidal component of
the Eisenstein series `E(·, ω|·|^ν, f_ν) = kpEisensteinSeries D σ (F ν)` along every standard
block parabolic subgroup other than the Borel subgroup vanishes
(`KPHasVanishingCuspidalComponent`). -/
def KPEisensteinSeriesCuspidalComponentStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
      IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
    ∀ P : BlockShape r, P ≠ BlockShape.singletons r →
      KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P (kpEisensteinSeries D σ (F ν))

private theorem blockShape_length_eq_zero (P : BlockShape 0) : P.length = 0 := by
  by_contra h
  have hpos := P.positive ⟨0, Nat.pos_of_ne_zero h⟩
  have hle : P.size ⟨0, Nat.pos_of_ne_zero h⟩ ≤ ∑ i, P.size i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [P.sum_eq] at hle
  omega

private theorem blockShape_zero_eq (P Q : BlockShape 0) : P = Q := by
  have h1 := blockShape_length_eq_zero P
  have h2 := blockShape_length_eq_zero Q
  obtain ⟨lP, sP, pP, hP⟩ := P
  obtain ⟨lQ, sQ, pQ, hQ⟩ := Q
  simp only at h1 h2
  subst h1 h2
  obtain rfl : sP = sQ := funext fun i => i.elim0
  rfl

/-- Chamber vanishing and Fréchet continuation of one inducing section suffice for
vanishing of the non-Borel cuspidal components of regularized line jets which are
continuous and of moderate growth. -/
def KPEisensteinModerateJetCuspidalComponentStatement : Prop :=
  KPEisensteinSeriesCuspidalComponentStatement.{u, w} →
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ)
    (_hchar : IsKPEisensteinCharacter D c σ ε ω) (_hexp : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (U : Set (Fin r → ℂ))
    (f : D.cocycle.Extension → ℂ) (_hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (_hdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν = kpEisensteinSeries D σ (F ν))
    (_hmer : ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν g) U)
    (_hContinuation :
      letI := D.adelicTopology
      ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
        (hrho : IsClosedSubgroup rho)
        (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
        (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth),
        IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D)
          (kpCoverRationalLift D σ) Eis (fun _ => True)),
    ∀ (W : Set (Fin r → ℂ)) (d : (Fin r → ℂ) → ℂ)
      (G : (Fin r → ℂ) → D.cocycle.Extension → ℂ),
      IsOpen W → DifferentiableOn ℂ d W →
      (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => G ν g) W) →
      (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, d ν * Eis ν g = G ν g) →
      (∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
        letI := D.adelicTopology
        Continuous (lineJet G ν e j) ∧ HasModerateGrowth (kpNumberFieldAdelicProjection D) (lineJet G ν e j)) →
      ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ) (P : BlockShape r), P ≠ BlockShape.singletons r →
        KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P (lineJet G ν e j)

set_option maxHeartbeats 1600000 in
theorem kpEisensteinModerateJetCuspidalComponent :
    KPEisensteinModerateJetCuspidalComponentStatement.{u, w} := by
  intro hVanishing K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U f hf
    hdom hmer hContinuation W d G hWo hd hGd hGE hGsm ν₀ hν₀ e j P hP μ hμ F₀ hF₀ χ hχ hdec
  let := D.adelicTopology
  let : MeasurableSpace D.cocycle.Extension := borel _
  have : BorelSpace D.cocycle.Extension := ⟨rfl⟩
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (blockShape_zero_eq P _) hP
  set p := kpNumberFieldAdelicProjection D with hp_def
  have hpc : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  set θ := genuineEisensteinSeries σ P χ with hθ_def
  have : Countable K := numberField_countable K
  have : Countable (RationalGL K r) := inferInstance
  have hθm : Measurable θ :=
    Measurable.tsum fun _ => (hχ.1.comp (continuous_const.mul continuous_id)).measurable
  have hθle : ∀ g, ‖θ g‖ₑ ≤ ∑' c : RationalParabolicCosets K P, ‖χ (σ (Quotient.out c) * g)‖ₑ :=
    fun g => enorm_tsum_le_tsum_enorm
  -- The adelic matrix height on the cover.
  set ht : D.cocycle.Extension → ℝ := fun g => AdelicMatrixHeight.height K r (p g) with hht_def
  have hhtc : Continuous ht := (AdelicMatrixHeight.continuous_height K hr).comp hpc
  have hht1 : ∀ g, 1 ≤ ht g := fun g => AdelicMatrixHeight.one_le_height K r hr (p g)
  have hbint : ∀ (C : ℝ) (k : ℕ),
      Integrable (fun g => C * ht g ^ k * ‖θ g‖) (μ.restrict F₀) := by
    intro C k
    have hk : Integrable (fun g => ht g ^ k * ‖θ g‖) (μ.restrict F₀) := by
      refine ⟨((hhtc.pow k).aestronglyMeasurable.mul hθm.aestronglyMeasurable.norm), ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun g => ?_) (hdec k)
      rw [enorm_mul, Real.enorm_eq_ofReal (pow_nonneg (zero_le_one.trans (hht1 g)) k),
        enorm_norm]
      exact mul_le_mul' le_rfl (hθle g)
    simpa only [mul_assoc] using hk.const_mul C
  have hint_of_bound : ∀ φ : D.cocycle.Extension → ℂ, Continuous φ → ∀ (C : ℝ) (k : ℕ),
      (∀ g, ‖φ g‖ ≤ C * ht g ^ k) →
      Integrable (fun g => φ g * θ g) (μ.restrict F₀) := by
    intro φ hφ C k hb
    refine (hbint C k).mono' (hφ.aestronglyMeasurable.mul hθm.aestronglyMeasurable)
      (Eventually.of_forall fun g => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb g) (norm_nonneg _)
  -- The matrix embedding and the weights of the Fréchet spaces.
  obtain ⟨N, rho, hN, hrho, hgrowth⟩ := exists_kpMatrixEmbedding K r
  have hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hπcov := kpCoverProjection_isCoveringMap D hOpen hπ
  have hwt : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ g,
      Covering.CentralCover.growthWeight rho (kpCoverProjection D) R g ≤ C * ht g ^ k := by
    intro R
    obtain ⟨C, hC, k, hk⟩ := hgrowth R
    refine ⟨C, hC, k, fun g => ?_⟩
    have h := hk (kpCoverProjection D g)
    rwa [show kpCoverProjection D g = linearSchemeProjection p g from rfl,
      adelicHomeomorph_linearSchemeProjection] at h
  -- Integration against `θ` on `F₀` is continuous on every Fréchet space of the continuation.
  have hΛ : ∀ (R : ℝ) (L : Subgroup D.cocycle.Extension),
      ∃ Λ : Covering.CentralCover.UniformGrowthFrechetSpace hsmooth hcalc rho
          (kpCoverProjection D) (kpCoverRationalLift D σ) hN hrho R L →L[ℂ] ℂ,
        ∀ x, Λ x = ∫ g in F₀, Covering.CentralCover.UniformGrowthFrechetSpace.toFun hsmooth hcalc
          rho (kpCoverProjection D) (kpCoverRationalLift D σ) hN hrho R L x g * θ g ∂μ := by
    intro R L
    obtain ⟨C, hC, k, hk⟩ := hwt R
    refine Covering.CentralCover.exists_integralPairingCLM hsmooth hcalc rho
      (kpCoverProjection D) (kpCoverRationalLift D σ) hN hrho R L hπcov
      hθm.aestronglyMeasurable ?_
    calc ∫⁻ g in F₀, ENNReal.ofReal (Covering.CentralCover.growthWeight rho
          (kpCoverProjection D) R g) * ‖θ g‖ₑ ∂μ
        ≤ ∫⁻ g in F₀, ENNReal.ofReal C * (ENNReal.ofReal (ht g ^ k) *
          ∑' c : RationalParabolicCosets K P, ‖χ (σ (Quotient.out c) * g)‖ₑ) ∂μ := by
          refine lintegral_mono fun g => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hk g)) (hθle g)
      _ = ENNReal.ofReal C * ∫⁻ g in F₀, ENNReal.ofReal (ht g ^ k) *
          ∑' c : RationalParabolicCosets K P, ‖χ (σ (Quotient.out c) * g)‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hdec k)
  -- The pairing of the continued series with `θ`, and its vanishing in the dominant chamber.
  set ψ : (Fin r → ℂ) → ℂ := fun ν => ∫ g in F₀, Eis ν g * θ g ∂μ with hψ_def
  have hψdom : ∀ ν ∈ {ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)},
      ψ ν = 0 := by
    intro ν hν
    have hF := isFlatBorelFamily_flatBorelFamily p f
    have h := hVanishing K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp ν hν f hf _ hF P hP μ hμ
      F₀ hF₀ χ hχ hdec
    simp only [ψ, hdom ν hν _ hF]
    exact h.2
  -- Every chart of the Fréchet continuation gives a local numerator of `ψ`.
  have hcov : ∀ t : Fin r → ℂ, ∃ (Wt : Set (Fin r → ℂ)) (qt Φt : (Fin r → ℂ) → ℂ)
      (St : Set (Fin r → ℂ)), t ∈ Wt ∧ IsLocalNumeratorChart ψ Wt qt Φt St := by
    intro t
    obtain ⟨B, htB, R, L, -, F', S, hF', hF'eq⟩ := hContinuation rho hN hrho hsmooth hcalc t
    obtain ⟨Λ, hΛx⟩ := hΛ R L
    obtain ⟨q, hq0, Wt, hWto, hWtc, htW, hWB, hq, k, hk, hqk⟩ :=
      exists_holomorphicNumerator_of_isMeromorphicOn hF' ⟨t, htB⟩
    obtain ⟨hSo, hSd, -, -⟩ := hF'.flat Λ
    refine ⟨Wt, q, fun ν => Λ (k ν), Subtype.val '' S, htW, hWto, hWtc.isPreconnected, hq, ?_,
      hk Λ, hSo, fun x hx => hSd (hWB hx), ?_⟩
    · by_contra! h0
      exact hq0 (Filter.eventually_of_mem (hWto.mem_nhds htW) h0)
    · rintro _ ⟨hsW, s, hsS, rfl⟩
      have h1 := congrArg Λ (hqk s hsS hsW)
      rw [map_smul, smul_eq_mul, hΛx, (hF'eq s hsS).1] at h1
      exact h1
  -- The chart at `ν₀`.
  obtain ⟨B₀, hν₀B, R₀, L₀, -, F'₀, S₀, hF'₀, hF'eq₀⟩ :=
    hContinuation rho hN hrho hsmooth hcalc ν₀
  obtain ⟨Λ₀, hΛ₀⟩ := hΛ R₀ L₀
  obtain ⟨q₀, hq₀0, W₀, hW₀o, hW₀c, hν₀W₀, hW₀B, hq₀, k₀, hk₀, hqk₀⟩ :=
    exists_holomorphicNumerator_of_isMeromorphicOn hF'₀ ⟨ν₀, hν₀B⟩
  obtain ⟨hS₀o, hS₀d, -, -⟩ := hF'₀.flat Λ₀
  have hq₀ne : ∃ s ∈ W₀, q₀ s ≠ 0 := by
    by_contra! h0
    exact hq₀0 (Filter.eventually_of_mem (hW₀o.mem_nhds hν₀W₀) h0)
  set toF₀ := Covering.CentralCover.UniformGrowthFrechetSpace.toFun hsmooth hcalc rho
    (kpCoverProjection D) (kpCoverRationalLift D σ) hN hrho R₀ L₀ with htoF₀_def
  set ev₀ := fun g => Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho
    (kpCoverProjection D) (kpCoverRationalLift D σ) hN hrho R₀ L₀ g with hev₀_def
  have hev : ∀ g x, ev₀ g x = toF₀ x g := fun _ _ => rfl
  have hchart₀ : IsLocalNumeratorChart ψ W₀ q₀ (fun ν => Λ₀ (k₀ ν)) (Subtype.val '' S₀) := by
    refine ⟨hW₀o, hW₀c.isPreconnected, hq₀, hq₀ne, hk₀ Λ₀, hS₀o, fun x hx => hS₀d (hW₀B hx), ?_⟩
    rintro _ ⟨hsW, s, hsS, rfl⟩
    have h1 := congrArg Λ₀ (hqk₀ s hsS hsW)
    rw [map_smul, smul_eq_mul, hΛ₀, (hF'eq₀ s hsS).1] at h1
    exact h1
  have hΛk₀ : ∀ ν ∈ W₀, Λ₀ (k₀ ν) = 0 :=
    hchart₀.eqOn_zero hcov (isOpen_setOf_isKPEisensteinDominant l)
      (nonempty_setOf_isKPEisensteinDominant l) hψdom
  -- The regularization `G` against the numerator `k₀` near `ν₀`.
  set Ω := W ∩ W₀ with hΩ_def
  have hΩo : IsOpen Ω := hWo.inter hW₀o
  have hν₀Ω : ν₀ ∈ Ω := ⟨hν₀, hν₀W₀⟩
  have hUo : IsOpen U := (isMeromorphicOn_iff.mp (hmer 1)).1
  have hUd : Dense U := (isMeromorphicOn_iff.mp (hmer 1)).2.1
  have hrel : ∀ g, ∀ ν ∈ Ω, q₀ ν * G ν g = d ν * toF₀ (k₀ ν) g := by
    intro g
    have hdense : Ω ⊆ closure ((Ω ∩ U) ∩ Subtype.val '' S₀) := fun x hx =>
      closure_minimal (fun y hy => (hΩo.inter hUo).inter_closure ⟨hy, hS₀d (hW₀B hy.1.2)⟩)
        isClosed_closure (hUd.open_subset_closure_inter hΩo hx)
    refine EqOn.of_subset_closure ?_ ?_ ?_ (fun x hx => hx.1.1) hdense
    · rintro _ ⟨⟨hνΩ, hνU⟩, s, hsS, rfl⟩
      beta_reduce
      rw [← hGE g s ⟨hνΩ.1, hνU⟩]
      have h2 := congrArg (fun x => toF₀ x g) (hqk₀ s hsS hνΩ.2)
      simp only [toF₀, Covering.CentralCover.UniformGrowthFrechetSpace.toFun_smul, Pi.smul_apply,
        smul_eq_mul, (hF'eq₀ s hsS).1] at h2
      rw [show toF₀ (k₀ s) g = q₀ s * Eis s g from h2.symm]
      ring
    · exact (hq₀.mono inter_subset_right).continuousOn.mul
        ((hGd g).mono inter_subset_left).continuousOn
    · refine (hd.mono inter_subset_left).continuousOn.mul ?_
      exact (((hk₀ (ev₀ g)).mono inter_subset_right).congr fun ν _ => (hev g (k₀ ν)).symm).continuousOn
  -- A uniform bound for `G` near `ν₀`.
  obtain ⟨ρ₁, hρ₁, hρ₁Ω⟩ : ∃ ρ₁ > 0, closedBall ν₀ ρ₁ ⊆ Ω := by
    obtain ⟨ε', hε', hε'Ω⟩ := Metric.isOpen_iff.mp hΩo ν₀ hν₀Ω
    exact ⟨ε' / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hε'Ω⟩
  have hKc : IsCompact (closedBall ν₀ ρ₁) := isCompact_closedBall ν₀ ρ₁
  obtain ⟨Bk, hBk⟩ := Covering.CentralCover.exists_bound_weightedOne hsmooth hcalc rho
    (kpCoverProjection D) (kpCoverRationalLift D σ) hN hrho R₀ L₀ hKc (h := k₀)
    (fun φ => ((hk₀ φ).mono (hρ₁Ω.trans inter_subset_right)).continuousOn)
  obtain ⟨Bd, hBd⟩ := hKc.exists_bound_of_continuousOn
    ((hd.mono (hρ₁Ω.trans inter_subset_left)).continuousOn)
  set wOne := Covering.CentralCover.weightedOneCLM hsmooth hcalc rho (kpCoverProjection D)
    (kpCoverRationalLift D σ) hN hrho R₀ L₀ with hwOne_def
  set wt := Covering.CentralCover.growthWeight rho (kpCoverProjection D) R₀ with hwt_def
  have hwt0 : ∀ g, 0 < wt g := Covering.CentralCover.growthWeight_pos rho (kpCoverProjection D)
    hN R₀
  have hwOne : ∀ x g, (wOne x g : ℂ) = toF₀ x g * ((wt g : ℝ) : ℂ)⁻¹ := fun x g =>
    Covering.CentralCover.weightedOneCLM_apply hsmooth hcalc rho (kpCoverProjection D)
      (kpCoverRationalLift D σ) hN hrho R₀ L₀ x g
  have hballΩ : ball ν₀ ρ₁ ⊆ Ω := ball_subset_closedBall.trans hρ₁Ω
  have hnum_d : ∀ g, DifferentiableOn ℂ (fun ν => d ν * (wOne (k₀ ν) g : ℂ)) (ball ν₀ ρ₁) := by
    intro g
    simp_rw [hwOne]
    refine (hd.mono (hballΩ.trans inter_subset_left)).mul ?_
    refine DifferentiableOn.mul_const ?_ _
    exact ((hk₀ (ev₀ g)).mono (hballΩ.trans inter_subset_right)).congr fun ν _ =>
      (hev g (k₀ ν)).symm
  have hloc : ∀ g, ∃ Nb ∈ 𝓝 ν₀, ∃ M : ℝ, ∀ s ∈ Nb,
      ‖d s * (wOne (k₀ s) g : ℂ)‖ ≤ M * ‖q₀ s‖ := by
    intro g
    have hcont : ContinuousAt (fun ν => G ν g) ν₀ :=
      ((hGd g).differentiableAt (hWo.mem_nhds hν₀)).continuousAt
    refine ⟨_, inter_mem (hΩo.mem_nhds hν₀Ω)
      (hcont.norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_one ‖G ν₀ g‖))),
      (‖G ν₀ g‖ + 1) * (wt g)⁻¹, fun s hs => ?_⟩
    have hs2 : ‖G s g‖ < ‖G ν₀ g‖ + 1 := hs.2
    have hnum : d s * (wOne (k₀ s) g : ℂ) = q₀ s * G s g * ((wt g : ℝ) : ℂ)⁻¹ := by
      rw [hwOne, ← mul_assoc, ← hrel g s hs.1]
    rw [hnum, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hwt0 g)]
    calc ‖q₀ s‖ * ‖G s g‖ * (wt g)⁻¹ = (‖q₀ s‖ * (wt g)⁻¹) * ‖G s g‖ := by ring
      _ ≤ (‖q₀ s‖ * (wt g)⁻¹) * (‖G ν₀ g‖ + 1) :=
          mul_le_mul_of_nonneg_left hs2.le
            (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (hwt0 g).le))
      _ = (‖G ν₀ g‖ + 1) * (wt g)⁻¹ * ‖q₀ s‖ := by ring
  obtain ⟨V, hVo, hν₀V, hVball, H, hHd, hHeq, hHb⟩ :=
    Langlands.Analysis.exists_uniform_division isOpen_ball (mem_ball_self hρ₁)
      (hq₀.mono (hballΩ.trans inter_subset_right)) hq₀0 hnum_d hloc
  obtain ⟨MH, hMH⟩ := hHb univ ⟨Bd * Bk, fun s hs g _ => by
    rw [norm_mul]
    have hs' : s ∈ closedBall ν₀ ρ₁ := ball_subset_closedBall hs
    exact mul_le_mul (hBd s hs') ((lp.norm_apply_le_norm (by simp) _ g).trans (hBk s hs'))
      (norm_nonneg _) ((norm_nonneg _).trans (hBd s hs'))⟩
  have hVΩ : V ⊆ Ω := hVball.trans hballΩ
  have hVW : V ⊆ W := hVΩ.trans inter_subset_left
  have hVW₀ : V ⊆ W₀ := hVΩ.trans inter_subset_right
  have hdenseV : V ⊆ closure (V ∩ {s | q₀ s ≠ 0}) := by
    intro x hx
    rw [_root_.mem_closure_iff]
    intro O hO hxO
    obtain ⟨w', hw', hq'⟩ := exists_ne_zero_of_differentiableOn hW₀o hW₀c.isPreconnected hq₀
      hq₀ne (hO.inter hVo) (inter_subset_right.trans hVW₀) ⟨x, hxO, hx⟩
    exact ⟨w', hw'.1, hw'.2, hq'⟩
  have hHG : ∀ s ∈ V, ∀ g, G s g = H s g * ((wt g : ℝ) : ℂ) := by
    intro s hs g
    have hw : ((wt g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hwt0 g).ne'
    refine EqOn.of_subset_closure (f := fun s => G s g) (g := fun s => H s g * ((wt g : ℝ) : ℂ))
      ?_ ((hGd g).mono hVW).continuousOn ((hHd g).continuousOn.mul continuousOn_const)
      inter_subset_left hdenseV hs
    rintro s ⟨hsV, hsq⟩
    have h2 : q₀ s * H s g = q₀ s * (G s g * ((wt g : ℝ) : ℂ)⁻¹) := by
      rw [hHeq g s hsV, hwOne, ← mul_assoc, ← hrel g s (hVΩ hsV), mul_assoc]
    have h3 := mul_left_cancel₀ hsq h2
    change G s g = H s g * ((wt g : ℝ) : ℂ)
    rw [h3, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hMH ν₀ hν₀V 1 (mem_univ _))
  obtain ⟨Cw, hCw, kw, hkw⟩ := hwt R₀
  have hGb : ∀ s ∈ V, ∀ g, ‖G s g‖ ≤ (MH * Cw) * ht g ^ kw := by
    intro s hs g
    rw [hHG s hs g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hwt0 g),
      mul_assoc]
    exact mul_le_mul (hMH s hs g (mem_univ _)) (hkw g) (hwt0 g).le hMH0
  -- The pairing of `G` with `θ` vanishes near `ν₀`.
  have hcontG : ∀ ν ∈ W, Continuous (G ν) := by
    intro ν hν
    have h := (hGsm ν hν e 0).1
    have heq : lineJet G ν e 0 = G ν := by
      funext x
      simp [lineJet]
    rwa [heq] at h
  have hΨ : ∀ s ∈ V, ∫ g in F₀, G s g * θ g ∂μ = 0 := by
    have hΨc : ContinuousOn (fun s => ∫ g in F₀, G s g * θ g ∂μ) V := by
      refine continuousOn_of_dominated (bound := fun g => (MH * Cw) * ht g ^ kw * ‖θ g‖)
        (fun s hs => (hcontG s (hVW hs)).aestronglyMeasurable.mul hθm.aestronglyMeasurable)
        (fun s hs => Eventually.of_forall fun g => ?_) (hbint _ _)
        (Eventually.of_forall fun g => ((hGd g).mono hVW).continuousOn.mul continuousOn_const)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hGb s hs g) (norm_nonneg _)
    have h0 : ∀ s ∈ V, q₀ s ≠ 0 → ∫ g in F₀, G s g * θ g ∂μ = 0 := by
      intro s hs hq
      have h1 : q₀ s * ∫ g in F₀, G s g * θ g ∂μ = d s * Λ₀ (k₀ s) := by
        rw [← integral_const_mul, hΛ₀, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        change q₀ s * (G s g * θ g) = d s * (toF₀ (k₀ s) g * θ g)
        rw [← mul_assoc, hrel g s (hVΩ hs), mul_assoc]
      rw [hΛk₀ s (hVW₀ hs), mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hq
    intro s hs
    exact EqOn.of_subset_closure (f := fun s => ∫ g in F₀, G s g * θ g ∂μ) (g := fun _ => 0)
      (fun s hs => h0 s hs.1 hs.2) hΨc continuousOn_const inter_subset_left hdenseV hs
  -- The line jet: Cauchy's formula on a small circle in the direction `e`.
  have hlineV : IsOpen {t : ℂ | ν₀ + t • e ∈ V} := hVo.preimage (by fun_prop)
  obtain ⟨ρ, hρ, hρV⟩ : ∃ ρ > 0, closedBall (0 : ℂ) ρ ⊆ {t : ℂ | ν₀ + t • e ∈ V} := by
    obtain ⟨ε', hε', hε'V⟩ := Metric.isOpen_iff.mp hlineV 0 (by simpa using hν₀V)
    exact ⟨ε' / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hε'V⟩
  have hjet := integral_iteratedDeriv_mul_eq_zero (μ := μ.restrict F₀)
    hθm.stronglyMeasurable (hbint (MH * Cw) kw) hρ (h := fun t g => G (ν₀ + t • e) g)
    (fun g => ((hGd g).mono hVW).comp (by fun_prop) fun t ht => hρV ht)
    (fun t ht => (hcontG _ (hVW (hρV (sphere_subset_closedBall ht)))).stronglyMeasurable)
    (fun t ht g => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hGb _ (hρV (sphere_subset_closedBall ht)) g)
        (norm_nonneg _))
    (fun t ht => hΨ _ (hρV (sphere_subset_closedBall ht))) j
  -- Only ordinary polynomial growth of the jet is needed for integrability.
  obtain ⟨hjetc, Cj, -, kj, hCjb⟩ := hGsm ν₀ hν₀ e j
  exact ⟨hint_of_bound _ hjetc Cj kj hCjb, hjet⟩

set_option maxHeartbeats 1600000 in
/-- The cuspidal component of a regularized Eisenstein jet vanishes along every non-Borel
standard block parabolic subgroup when the series of the chosen section admits Fréchet
meromorphic continuation and vanishes against the cuspidal tests in the convergence chamber. -/
theorem kpEisensteinJetCuspidalComponent_of_section_continuation
    (hVanishing : KPEisensteinSeriesCuspidalComponentStatement.{u, w})
    (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ)
    (hchar : IsKPEisensteinCharacter D c σ ε ω) (hexp : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (U : Set (Fin r → ℂ))
    (f : D.cocycle.Extension → ℂ) (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (hdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν g) U)
    (hContinuation :
      letI := D.adelicTopology
      ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
        (hrho : IsClosedSubgroup rho)
        (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
        (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth),
        IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D)
          (kpCoverRationalLift D σ) Eis (fun _ => True)) :
    ∀ (W : Set (Fin r → ℂ)) (d : (Fin r → ℂ) → ℂ)
      (G : (Fin r → ℂ) → D.cocycle.Extension → ℂ),
      IsOpen W → DifferentiableOn ℂ d W →
      (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => G ν g) W) →
      (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, d ν * Eis ν g = G ν g) →
      (∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
        IsKPSmoothMetaplecticForm D σ ε (lineJet G ν e j)) →
      ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ) (P : BlockShape r), P ≠ BlockShape.singletons r →
        KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P (lineJet G ν e j) := by
  intro W d G hWo hd hGd hGE hGsm
  apply kpEisensteinModerateJetCuspidalComponent hVanishing K n r A D c hOpen hπ hA σ hσ
    ε ω l hchar hexp Eis U f hf hdom hmer hContinuation W d G hWo hd hGd hGE
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  intro ν₀ hν₀ e j
  obtain ⟨kj, hkj⟩ := (hGsm ν₀ hν₀ e j).2.2.2.2.2.2
  obtain ⟨Cj, hCj, hCjb⟩ := hkj 1
  have hone : envelopingDerivative p 1 (lineJet G ν₀ e j) = lineJet G ν₀ e j := by
    funext x
    obtain ⟨h, hh⟩ := (hGsm ν₀ hν₀ e j).2.2.2.2.1 x
    rw [envelopingDerivative_eq_of_slice (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) 1 hh,
      ArchimedeanGL.envelopingAction_one]
    have heq := (mem_of_mem_nhds hh) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
    simpa only [mul_one] using heq.symm
  rw [hone] at hCjb
  exact ⟨(hGsm ν₀ hν₀ e j).1, Cj, hCj, kj, hCjb⟩

/-- The Fréchet form of the meromorphic continuation (`KPCoverFrechetContinuationStatement`) and
the vanishing of the non-Borel cuspidal components of the Eisenstein series in the range of
absolute convergence (`KPEisensteinSeriesCuspidalComponentStatement`) imply
`KPEisensteinJetCuspidalComponentStatement`. -/
theorem kpEisensteinJetCuspidalComponent_of_inputs
    (h₁ : KPCoverFrechetContinuationStatement.{u, w})
    (h₂ : KPEisensteinSeriesCuspidalComponentStatement.{u, w}) :
    KPEisensteinJetCuspidalComponentStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf
  exact kpEisensteinJetCuspidalComponent_of_section_continuation h₂ K n r A D c hOpen hπ hA σ hσ
    ε ω l hchar hexp (fun ν => Eis ν f) U f hf (fun ν hν => hdom ν hν f hf) (hmer f hf)
    (h₁ K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf)

/-- **Reduction of the cuspidal components of the Eisenstein jets.** The Fréchet form of the
meromorphic continuation (`KPCoverFrechetContinuationStatement`) and the vanishing of the
non-Borel cuspidal components of the Eisenstein series in the range of absolute convergence
(`KPEisensteinSeriesCuspidalComponentStatement`) together imply
`KPEisensteinJetCuspidalComponentStatement`. -/
def KPEisensteinJetCuspidalComponentReductionStatement : Prop :=
  KPCoverFrechetContinuationStatement.{u, w} →
    KPEisensteinSeriesCuspidalComponentStatement.{u, w} →
      KPEisensteinJetCuspidalComponentStatement.{u, w}

theorem kpEisensteinJetCuspidalComponentReduction :
    KPEisensteinJetCuspidalComponentReductionStatement.{u, w} :=
  fun h₁ h₂ => kpEisensteinJetCuspidalComponent_of_inputs h₁ h₂

end Langlands.KazhdanPatterson
