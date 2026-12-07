import Langlands.Analysis.SeveralComplex.UniformSliceDivision
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Covering.CentralCoverUniformGrowthEvaluation
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Global.AdelicRepresentationHeightPropernessProof
import Langlands.GroupScheme.GeneralLinearRelativeDimension

/-!
# Uniform holomorphy of the continued Kazhdan–Patterson series

The scalar continuations agree wherever both are holomorphic, by comparison on
the common chamber of absolute convergence. The Fréchet continuation then
supplies local denominators with bounds uniform on compact sets of the cover.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

private theorem isOpen_setOf_isKPRegularParameter {r : ℕ} (a : ℝ) :
    IsOpen {ν : Fin r → ℂ | IsKPRegularParameter a ν} := by
  have heq : {ν : Fin r → ℂ | IsKPRegularParameter a ν} =
      ⋂ i : Fin r, ⋂ j : Fin r, {ν : Fin r → ℂ | j.val = i.val + 1 →
        a < (ν i).re - (ν j).re} := by
    ext ν
    simp [IsKPRegularParameter]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : j.val = i.val + 1
  · simp only [hij, true_implies]
    exact isOpen_lt continuous_const (by fun_prop)
  · simp [hij]

private theorem nonempty_regular_inter_dominant {r : ℕ} (a : ℝ) (l : Fin r → ℝ) :
    ({ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)} ∩
      {ν : Fin r → ℂ | IsKPRegularParameter a ν}).Nonempty := by
  let b := max a 1 + 2 * ‖l‖ + 1
  let ν : Fin r → ℂ := fun i => ((-b * (i.val : ℝ) : ℝ) : ℂ)
  have hgap (i j : Fin r) (hij : j.val = i.val + 1) : (ν i).re - (ν j).re = b := by
    have h' : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij
    simp only [ν, Complex.ofReal_re, h']
    ring
  refine ⟨ν, ⟨?_, ?_⟩⟩
  · intro i j hij
    have hi := (abs_le.mp (Real.norm_eq_abs (l i) ▸ norm_le_pi_norm l i)).1
    have hj := (abs_le.mp (Real.norm_eq_abs (l j) ▸ norm_le_pi_norm l j)).2
    have := le_max_right a 1
    linarith [hgap i j hij]
  · intro i j hij
    rw [hgap i j hij]
    linarith [le_max_left a 1, norm_nonneg l]

/-- Continuations with the dominant-chamber and sufficiently-regular normalizations
agree on their common domain of holomorphy. -/
private theorem eq_of_kpContinuations {K : Type u} [Field K] [NumberField K] {r : ℕ}
    {E : Type v} [Group E] {p : E →* AdelicGL K r} {series : (E → ℂ) → E → ℂ}
    {f : E → ℂ} {l : Fin r → ℝ} {Φ Ψ : (Fin r → ℂ) → E → ℂ}
    {U V : Set (Fin r → ℂ)}
    (hΦ : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F → Φ ν = series (F ν))
    (hΨ : IsKPEisensteinContinuation p series f Ψ)
    (hmerΦ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U)
    (hmerΨ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Ψ ν g) V) :
    ∀ ν ∈ U, ν ∈ V → Φ ν = Ψ ν := by
  obtain ⟨a, ha⟩ := hΨ
  intro ν hν hν'
  funext g
  refine (hmerΦ g).eq_of_eqOn_isOpen (hmerΨ g)
    ((isOpen_setOf_isKPEisensteinDominant l).inter (isOpen_setOf_isKPRegularParameter a))
    (nonempty_regular_inter_dominant a l) ?_ ν hν hν'
  intro z hz _ _
  have hF := isFlatBorelFamily_flatBorelFamily p f
  show Φ z g = Ψ z g
  rw [hΦ z hz.1 _ hF, ha z hz.2 _ hF]

set_option maxHeartbeats 800000 in
/-- The local Fréchet representative supplies an ordinary holomorphic numerator for
the scalar continuation, with compact bounds and rational invariance. -/
private theorem exists_uniformDenominator_of_frechet {K : Type u} [Field K] [NumberField K]
    {r N d : ℕ} {E : Type v} [Group E] [TopologicalSpace E]
    {rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)} {hN : 0 < N}
    {hrho : IsClosedSubgroup rho}
    {hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom}
    {hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth}
    {π : E →* AdelicGroupPoints K (kpLinearScheme K r)}
    {σ : AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* E}
    (hπ : Continuous π) {Φ Ψ : (Fin r → ℂ) → E → ℂ} {U V : Set (Fin r → ℂ)}
    (hmer : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U)
    (hVo : IsOpen V) (hVd : Dense V) (heq : ∀ ν ∈ U, ν ∈ V → Φ ν = Ψ ν)
    {P : (E → ℂ) → Prop}
    (hF : IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ Ψ P)
    (ν₀ : Fin r → ℂ) :
    ∃ a : (Fin r → ℂ) → ℂ, AnalyticAt ℂ a ν₀ ∧ ¬ a =ᶠ[𝓝 ν₀] 0 ∧
      ∃ W : Set (Fin r → ℂ), IsOpen W ∧ ν₀ ∈ W ∧ DifferentiableOn ℂ a W ∧
      ∃ H : (Fin r → ℂ) → E → ℂ, (∀ g, DifferentiableOn ℂ (fun ν => H ν g) W) ∧
        (∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M) ∧
        (∀ ν ∈ W, Continuous (H ν) ∧ IsLeftInvariantUnder σ.range (H ν)) ∧
        ∀ ν ∈ W ∩ U, ∀ g, a ν * Φ ν g = H ν g := by
  obtain ⟨B, hν₀B, R, L, -, F', D, hF', hrep⟩ := hF ν₀
  obtain ⟨a, ha, hane, W, hWo, hν₀W, hWB, had, H, hH, hbound, hprop, hnum⟩ :=
    exists_uniform_of_isMeromorphicOn hsmooth hcalc rho π σ hN hrho R L hF' ⟨ν₀, hν₀B⟩
  let c : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hnorm : Continuous (RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho) := by
    have heq : RepresentationGrowth.adelicSourceNorm K (kpLinearScheme K r) rho = fun g =>
        c⁻¹ * RepresentationGrowth.adelicHeight K (kpLinearScheme K r) rho g := by
      funext g
      rw [RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm]
      change _ = c⁻¹ * (c * _)
      rw [inv_mul_cancel_left₀ hc.ne']
    rw [heq]
    exact continuous_const.mul (RepresentationGrowth.continuous_adelicHeight K _ rho hN)
  have hweight : Continuous (growthWeight rho π R) :=
    (hnorm.comp hπ).rpow_const fun g =>
      Or.inl (RepresentationGrowth.adelicSourceNorm_pos K (kpLinearScheme K r) rho hN (π g)).ne'
  refine ⟨a, ha, hane, W, hWo, hν₀W, had, H, hH, ?_, hprop, ?_⟩
  · intro C hC
    obtain ⟨M, hM⟩ := (hC.image hweight).bddAbove
    exact hbound C ⟨M, fun g hg => hM ⟨g, hg, rfl⟩⟩
  · have hUo := (hmer 1).1
    have hS : W ∩ U ⊆ closure ((W ∩ U ∩ V) ∩ Subtype.val '' D) := by
      have hDB : (B : Set (Fin r → ℂ)) ⊆ closure (Subtype.val '' D) := by
        intro x hx
        exact image_closure_subset_closure_image continuous_subtype_val
          ⟨⟨x, hx⟩, hF'.2.1 _, rfl⟩
      have hsub : W ∩ U ∩ V ⊆ closure ((W ∩ U ∩ V) ∩ Subtype.val '' D) :=
        fun _ hx => ((hWo.inter hUo).inter hVo).inter_closure ⟨hx, hDB (hWB hx.1.1)⟩
      exact (hVd.open_subset_closure_inter (hWo.inter hUo)).trans
        (closure_minimal hsub isClosed_closure)
    intro ν hν g
    have heqS : EqOn (fun z => a z * Φ z g) (fun z => H z g)
        ((W ∩ U ∩ V) ∩ Subtype.val '' D) := by
      rintro _ ⟨⟨⟨htW, htU⟩, htV⟩, ⟨t, htD, rfl⟩⟩
      change a t * Φ t g = H t g
      rw [heq t htU htV, ← (hrep t htD).1]
      exact hnum t htD htW g
    exact heqS.of_subset_closure
      (((had.mono inter_subset_left).mul
        ((isMeromorphicOn_iff.mp (hmer g)).2.2.1.mono inter_subset_right)).continuousOn)
      ((hH g).continuousOn.mono inter_subset_left) (fun _ hx => hx.1.1) hS hν

/-- A locally meromorphic scalar normalization with pointwise bounds on the normalized series
preserves local uniform holomorphy, using the common denominator and bounded numerator. -/
private theorem isLocallyUniformHolomorphicAt_of_fraction
    {E : Type*} [TopologicalSpace E] {r : ℕ} {ν₀ : Fin r → ℂ}
    {W U D : Set (Fin r → ℂ)} (hW : IsOpen W) (hν₀ : ν₀ ∈ W)
    (hDo : IsOpen D) (hDd : Dense D) (hDU : D ⊆ U)
    {a p q c : (Fin r → ℂ) → ℂ} (ha : DifferentiableOn ℂ a W) (hane : ¬ a =ᶠ[𝓝 ν₀] 0)
    {Φ H : (Fin r → ℂ) → E → ℂ}
    (hΦ : ∀ g, ContinuousOn (fun ν => Φ ν g) U)
    (hH : ∀ g, DifferentiableOn ℂ (fun ν => H ν g) W)
    (hbound : ∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M)
    (hnum : ∀ ν ∈ W ∩ U, ∀ g, a ν * Φ ν g = H ν g)
    (hp : AnalyticAt ℂ p ν₀) (hq : AnalyticAt ℂ q ν₀)
    (hfrac : ∀ᶠ ν in 𝓝 ν₀, ν ∈ D → q ν ≠ 0 ∧ q ν * c ν = p ν)
    (hloc : ∀ g, ∃ M : ℝ, ∀ᶠ ν in 𝓝[D] ν₀, ‖c ν * Φ ν g‖ ≤ M) :
    IsLocallyUniformHolomorphicAt (fun ν g => c ν * Φ ν g) D ν₀ := by
  have hdenne : ¬ (fun ν => q ν * a ν) =ᶠ[𝓝 ν₀] 0 := by
    intro hz
    have hev : ∀ᶠ ν in 𝓝 ν₀, ν ∈ W ∧ q ν * a ν = 0 ∧ (ν ∈ D → q ν ≠ 0) := by
      filter_upwards [hW.mem_nhds hν₀, hz, hfrac] with ν hν hzero hf
      exact ⟨hν, hzero, fun h => (hf h).1⟩
    obtain ⟨V, hV, hVo, hν₀V⟩ := mem_nhds_iff.mp hev
    have hzVD : EqOn a 0 (V ∩ D) := fun ν hν =>
      (mul_eq_zero.mp (hV hν.1).2.1).resolve_left ((hV hν.1).2.2 hν.2)
    have hzV := hzVD.of_subset_closure (ha.continuousOn.mono fun _ h => (hV h).1)
      continuousOn_const inter_subset_left (hDd.open_subset_closure_inter hVo)
    exact hane (Filter.mem_of_superset (hVo.mem_nhds hν₀V) hzV)
  have hpbd : ∀ᶠ ν in 𝓝 ν₀, ‖p ν‖ < ‖p ν₀‖ + 1 :=
    (tendsto_order.mp hp.continuousAt.norm.tendsto).2 _ (by linarith)
  have hev : ∀ᶠ ν in 𝓝 ν₀, ν ∈ W ∧ AnalyticAt ℂ p ν ∧ AnalyticAt ℂ q ν ∧
      ‖p ν‖ < ‖p ν₀‖ + 1 ∧ (ν ∈ D → q ν ≠ 0 ∧ q ν * c ν = p ν) := by
    filter_upwards [hW.mem_nhds hν₀, hp.eventually_analyticAt, hq.eventually_analyticAt, hpbd, hfrac]
      with ν h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨V, hsub, hVo, hν₀V⟩ := mem_nhds_iff.mp hev
  have hpV : DifferentiableOn ℂ p V := fun ν hν => (hsub hν).2.1.differentiableAt.differentiableWithinAt
  have hqV : DifferentiableOn ℂ q V :=
    fun ν hν => (hsub hν).2.2.1.differentiableAt.differentiableWithinAt
  have hden := hqV.mul (ha.mono fun _ hν => (hsub hν).1)
  have hnum' : ∀ g, DifferentiableOn ℂ (fun ν => p ν * H ν g) V :=
    fun g => hpV.mul ((hH g).mono fun _ hν => (hsub hν).1)
  have hQ : ∀ g, ContinuousOn (fun ν => c ν * Φ ν g) (V ∩ D) := by
    intro g
    have hc := (((hpV.continuousOn.mono inter_subset_left).div
      (hqV.continuousOn.mono inter_subset_left) fun ν hν => ((hsub hν.1).2.2.2.2 hν.2).1).mul
      ((hΦ g).mono (inter_subset_right.trans hDU)))
    refine hc.congr fun ν hν => ?_
    have hν' := (hsub hν.1).2.2.2.2 hν.2
    change c ν * Φ ν g = (p ν / q ν) * Φ ν g
    rw [← hν'.2, mul_comm (q ν) (c ν), mul_div_cancel_right₀ _ hν'.1]
  have hdiv : ∀ ν ∈ V ∩ D, ∀ g, (q ν * a ν) * (c ν * Φ ν g) = p ν * H ν g := by
    intro ν hν g
    rw [← ((hsub hν.1).2.2.2.2 hν.2).2, ← hnum ν ⟨(hsub hν.1).1, hDU hν.2⟩ g]
    ring
  obtain ⟨B, hBo, hν₀B, -, G, hG, -, heq, -, hGb⟩ :=
    exists_uniform_extension_of_division hVo hν₀V hDo hDd hden hdenne hnum' hQ hdiv hloc
  refine ⟨B, hBo.mem_nhds hν₀B, G, hG, ?_, heq⟩
  intro C hC
  obtain ⟨M, hM⟩ := hbound C hC
  refine hGb C ⟨(‖p ν₀‖ + 1) * M, ?_⟩
  intro ν hν g hg
  rw [norm_mul]
  exact mul_le_mul (hsub hν).2.2.2.1.le (hM ν (hsub hν).1 g hg) (norm_nonneg _) (by positivity)

/-- Local power denominators for the finite product of completed factors. A factor that is
analytic at the centre uses exponent zero. Consequently the denominator never vanishes at points
where all the original factors are analytic. -/
private theorem exists_analyticAt_normalizingFraction {r : ℕ} (n : ℕ)
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ)
    (ν₀ : Fin r → ℂ) :
    ∃ p q : (Fin r → ℂ) → ℂ, AnalyticAt ℂ p ν₀ ∧ AnalyticAt ℂ q ν₀ ∧
      ∀ ν : Fin r → ℂ,
        (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))) →
        q ν ≠ 0 ∧ q ν * (∏ x ∈ Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2),
          Λ x.1 x.2 (1 + n * (ν x.1 - ν x.2))) = p ν := by
  classical
  let L (x : Fin r × Fin r) (ν : Fin r → ℂ) := 1 + (n : ℂ) * (ν x.1 - ν x.2)
  have hL (x : Fin r × Fin r) : AnalyticAt ℂ (L x) ν₀ := by
    have hi : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν x.1) ν₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) x.1).analyticAt ν₀
    have hj : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν x.2) ν₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) x.2).analyticAt ν₀
    exact analyticAt_const.add (analyticAt_const.mul (hi.sub hj))
  have hk (x : Fin r × Fin r) : ∃ k : ℕ, x.1 < x.2 →
      AnalyticAt ℂ (fun z => (z - L x ν₀) ^ k * Λ x.1 x.2 z) (L x ν₀) ∧
      (AnalyticAt ℂ (Λ x.1 x.2) (L x ν₀) → k = 0) := by
    by_cases hx : x.1 < x.2
    · by_cases hana : AnalyticAt ℂ (Λ x.1 x.2) (L x ν₀)
      · exact ⟨0, fun _ => ⟨by simpa only [pow_zero, one_mul], fun _ => rfl⟩⟩
      · obtain ⟨k, hk⟩ := hΛ x.1 x.2 hx (L x ν₀) (mem_univ _)
        exact ⟨k, fun _ => ⟨by simpa only [smul_eq_mul] using hk, fun h => (hana h).elim⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose k hk using hk
  let S := Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2)
  let Q (x : Fin r × Fin r) (ν : Fin r → ℂ) := (L x ν - L x ν₀) ^ k x
  refine ⟨fun ν => ∏ x ∈ S, Q x ν * Λ x.1 x.2 (L x ν), fun ν => ∏ x ∈ S, Q x ν,
    ?_, ?_, ?_⟩
  · refine Finset.analyticAt_fun_prod S fun x hx => ?_
    exact ((hk x (Finset.mem_filter.mp hx).2).1).comp (hL x)
  · exact Finset.analyticAt_fun_prod S fun x _ => ((hL x).sub analyticAt_const).pow _
  · intro ν hν
    constructor
    · refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
      have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
      by_cases he : L x ν = L x ν₀
      · have ha₀ : AnalyticAt ℂ (Λ x.1 x.2) (L x ν₀) := he ▸ hν x.1 x.2 hlt
        have h0 := (hk x hlt).2 ha₀
        simp [Q, h0]
      · exact pow_ne_zero _ (sub_ne_zero.mpr he)
    · exact (Finset.prod_mul_distrib (s := S)).symm

/-- On the regular set the quotient is locally uniformly holomorphic, and its values retain
continuity and left invariance from the numerator. -/
private theorem regular_of_uniformDenominator {r : ℕ} {E : Type*} [Group E]
    [TopologicalSpace E] [WeaklyLocallyCompactSpace E] {Γ : Subgroup E}
    {ν₀ : Fin r → ℂ} {W U : Set (Fin r → ℂ)} (hW : IsOpen W) (hν₀W : ν₀ ∈ W)
    (hU : IsOpen U) (hUd : Dense U) (hν₀U : ν₀ ∈ U)
    {a : (Fin r → ℂ) → ℂ} (ha : DifferentiableOn ℂ a W) (hane : ¬ a =ᶠ[𝓝 ν₀] 0)
    {Φ H : (Fin r → ℂ) → E → ℂ}
    (hΦ : ∀ g, ContinuousOn (fun ν => Φ ν g) U)
    (hH : ∀ g, DifferentiableOn ℂ (fun ν => H ν g) W)
    (hbound : ∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M)
    (hprop : ∀ ν ∈ W, Continuous (H ν) ∧ IsLeftInvariantUnder Γ (H ν))
    (hnum : ∀ ν ∈ W ∩ U, ∀ g, a ν * Φ ν g = H ν g) :
    (Continuous (Φ ν₀) ∧ IsLeftInvariantUnder Γ (Φ ν₀)) ∧
      IsLocallyUniformHolomorphicAt Φ U ν₀ := by
  have hloc (g : E) : ∃ M : ℝ, ∀ᶠ ν in 𝓝[U] ν₀, ‖Φ ν g‖ ≤ M := by
    have ht := ((hΦ g).continuousWithinAt hν₀U).norm.tendsto
    exact ⟨‖Φ ν₀ g‖ + 1, ((tendsto_order.mp ht).2 _ (by linarith)).mono fun _ h => h.le⟩
  obtain ⟨V, hVo, hν₀V, hVW, G, hG, hmul, heq, hcl, hGb⟩ :=
    exists_uniform_extension_of_division hW hν₀W hU hUd ha hane hH
      (fun g => (hΦ g).mono inter_subset_right) hnum hloc
  have hGb' : ∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ V, ∀ g ∈ C, ‖G ν g‖ ≤ M :=
    fun C hC => hGb C (hbound C hC)
  let S := (V ∩ U) ∩ {ν | a ν ≠ 0}
  have hgood (ν : Fin r → ℂ) (hν : ν ∈ S) : G ν = fun g => (a ν)⁻¹ * H ν g := by
    funext g
    rw [← hmul ν hν.1.1 g, ← mul_assoc, inv_mul_cancel₀ hν.2, one_mul]
  have hν₀cl : ν₀ ∈ closure S := hcl ⟨hν₀V, hν₀U⟩
  have hν₀eq : Φ ν₀ = G ν₀ := funext (heq ν₀ ⟨hν₀V, hν₀U⟩)
  refine ⟨?_, V, hVo.mem_nhds hν₀V, G, hG, hGb', heq⟩
  rw [hν₀eq]
  refine ⟨continuous_of_locallyUniform hVo hν₀V hG hGb' (fun ν hν => ?_) hν₀cl, ?_⟩
  · rw [hgood ν hν]
    exact continuous_const.mul (hprop ν (hVW hν.1.1)).1
  · intro x hx g
    have hS : EqOn (fun ν => G ν (x * g)) (fun ν => G ν g) S := by
      intro ν hν
      change G ν (x * g) = G ν g
      rw [hgood ν hν]
      exact congrArg (fun z => (a ν)⁻¹ * z) ((hprop ν (hVW hν.1.1)).2 x hx g)
    exact hS.of_subset_closure ((hG (x * g)).continuousOn.mono inter_subset_left)
      ((hG g).continuousOn.mono inter_subset_left) inter_subset_left hcl ⟨hν₀V, hν₀U⟩

/-- The Fréchet continuation and scalar holomorphy theorem imply the uniform analytic properties
of the Kazhdan–Patterson series. -/
def KPEisensteinUniformHolomorphyReductionStatement : Prop :=
  KPCoverSmoothSectionsStatement.{u} → KPEisensteinHolomorphyStatement.{u} →
    KPEisensteinUniformHolomorphyStatement.{u}

set_option maxHeartbeats 1600000 in
/-- The residue hypothesis in `KPEisensteinUniformHolomorphyStatement` provides scalar bounds
for extending the exceptional normalization holomorphically with compact uniformity. -/
theorem kpEisensteinUniformHolomorphy_of_smoothSections :
    KPEisensteinUniformHolomorphyReductionStatement.{u} := by
  intro hSmooth hHol K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hproj : Continuous (kpCoverProjection D) :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp
      (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsmooth
  let ρ₀ : MatrixRepresentation (kpLinearScheme K r) (Fin r) := 𝟙 (kpLinearScheme K r)
  have hρ₀ : IsClosedSubgroup ρ₀ := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  obtain ⟨N, ρ₁, hN, hρ₁, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ₀ hρ₀ hsmooth hcalc
  obtain ⟨haar, hhaar⟩ := exists_isCovolumeOneAdeleHaar K
  intro ω l hω hl χ hχ Λ hΛ Eis U hEis hmer f hf
  obtain ⟨Ψ, V, hΨ⟩ :=
    (hSmooth K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar).1 ω l hω hl
  obtain ⟨hΨcont, hΨmer, hΨFr⟩ := hΨ f hf
  have hmerf := hmer f hf
  have hUo : IsOpen U := (hmerf 1).1
  have hUd : Dense U := (hmerf 1).2.1
  have hΦc (g : D.cocycle.Extension) : ContinuousOn (fun ν => Eis ν f g) U :=
    ((isMeromorphicOn_iff.mp (hmerf g)).2.2.1).continuousOn
  have heq := eq_of_kpContinuations (fun ν hν F hF => hEis ν hν f hf F hF) hΨcont hmerf hΨmer
  have hloc := exists_uniformDenominator_of_frechet hproj hmerf
    (hΨmer 1).1 (hΨmer 1).2.1 heq (hΨFr ρ₁ hN hρ₁ hsmooth hcalc)
  have hreg (ν₀ : Fin r → ℂ) (hν₀ : ν₀ ∈ U) :
      (Continuous (Eis ν₀ f) ∧ IsLeftInvariantUnder (kpCoverRationalLift D σ).range (Eis ν₀ f)) ∧
        IsLocallyUniformHolomorphicAt (fun ν => Eis ν f) U ν₀ := by
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc ν₀
    exact regular_of_uniformDenominator hWo hν₀W hUo hUd hν₀ ha hane hΦc hH hbound hprop hnum
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ :=
    fun i j hij => (hΛ i j hij).1
  refine ⟨?_, fun ν₀ hν₀ => (hreg ν₀ hν₀).2, ?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨hc, hi⟩ := (hreg ν hν).1
    rw [range_kpCoverRationalLift] at hi
    exact ⟨hc, fun x g => hi (σ x) ⟨x, rfl⟩ g⟩
  · intro ν₀
    obtain ⟨a, ha₀, hane, W, hWo, hν₀W, -, H, hH, hbound, -, hnum⟩ := hloc ν₀
    exact ⟨a, ha₀, hane, W, hWo.mem_nhds hν₀W, H, hH, hbound, hnum⟩
  · intro ν₀ hdom hT
    let D₁ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}
    let c₁ (ν : Fin r → ℂ) := ∏ x ∈ Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2),
      Λ x.1 x.2 (1 + n * (ν x.1 - ν x.2))
    have hD₁o : IsOpen D₁ := hUo.inter (isOpen_setOf_forall_analyticAt_affine n 1 Λ)
    have hD₁d : Dense D₁ :=
      hUd.inter_of_isOpen_left (dense_setOf_forall_analyticAt_affine n 1 hΛm) hUo
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, -, hnum⟩ := hloc ν₀
    obtain ⟨p, q, hp, hq, hpq⟩ := exists_analyticAt_normalizingFraction n Λ hΛm ν₀
    have hfrac : ∀ᶠ ν in 𝓝 ν₀, ν ∈ D₁ → q ν ≠ 0 ∧ q ν * c₁ ν = p ν :=
      Filter.Eventually.of_forall fun ν hν => hpq ν hν.2
    have hpoint (g : D.cocycle.Extension) :
        ∃ M : ℝ, ∀ᶠ ν in 𝓝[D₁] ν₀, ‖c₁ ν * Eis ν f g‖ ≤ M := by
      obtain ⟨B, hB, G, hG, heqG⟩ :=
        (hHol K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl).2
          χ hχ Λ hΛ Eis U hEis hmer f hf g ν₀ hdom hT
      have hbd := (tendsto_order.mp (hG.differentiableAt hB).continuousAt.norm.tendsto).2
        (‖G ν₀‖ + 1) (by linarith)
      refine ⟨‖G ν₀‖ + 1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hB, self_mem_nhdsWithin, nhdsWithin_le_nhds hbd]
        with ν hνB hνD hνbd
      rw [show c₁ ν * Eis ν f g = G ν from heqG ν ⟨hνB, hνD.1⟩ hνD.2]
      exact hνbd.le
    exact isLocallyUniformHolomorphicAt_of_fraction hWo hν₀W hD₁o hD₁d (fun _ h => h.1)
      ha hane hΦc hH hbound hnum hp hq hfrac hpoint
  · intro hexc θ hθ
    let D₀ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    let c₀ (ν : Fin r → ℂ) := (∏ x ∈ Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2),
      Λ x.1 x.2 (n * (ν x.1 - ν x.2)))⁻¹
    have hD₀o : IsOpen D₀ := by
      have h := isOpen_setOf_forall_analyticAt_affine n 0 Λ
      simp only [zero_add] at h
      exact hUo.inter h
    have hD₀d : Dense D₀ := by
      have h := dense_setOf_forall_analyticAt_affine n 0 hΛm
      simp only [zero_add] at h
      exact hUd.inter_of_isOpen_left h hUo
    obtain ⟨a, -, hane, W, hWo, h0W, ha, H, hH, hbound, -, hnum⟩ := hloc 0
    obtain ⟨C, hC, hCe⟩ := hexc.exists_analyticAt_normalizingFactor hl hχ hΛ
    have hfrac : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
        ν ∈ D₀ → (1 : ℂ) ≠ 0 ∧ 1 * c₀ ν = C ν := by
      filter_upwards [hCe] with ν hν hνD
      exact ⟨one_ne_zero, by rw [one_mul]; exact (hν hνD.2).symm⟩
    have hpoint (g : D.cocycle.Extension) :
        ∃ M : ℝ, ∀ᶠ ν in 𝓝[D₀] (0 : Fin r → ℂ), ‖c₀ ν * Eis ν f g‖ ≤ M := by
      have hbd := (tendsto_order.mp (hθ f hf g).norm).2 (‖θ f g‖ + 1) (by linarith)
      exact ⟨‖θ f g‖ + 1, hbd.mono fun _ h => h.le⟩
    exact isLocallyUniformHolomorphicAt_of_fraction hWo h0W hD₀o hD₀d (fun _ h => h.1)
      ha hane hΦc hH hbound hnum hC analyticAt_const hfrac hpoint

end Langlands.KazhdanPatterson
