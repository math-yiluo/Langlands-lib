import Langlands.Analysis.SeveralComplex.UniformSliceDivision
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Covering.CentralCoverUniformGrowthEvaluation
import Langlands.Covering.GenuineBorelAverageComparison
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalBorelConstantTermLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermReduction
import Langlands.Global.AdelicRepresentationHeightPropernessProof
import Langlands.GroupScheme.GeneralLinearRelativeDimension

/-!
# Meromorphy of the Borel constant term of the continued Kazhdan–Patterson Eisenstein series

`KPContinuedConstantTermMeromorphyStatement` asserts that the Borel constant term
`ν ↦ borelConstantTerm (Eis ν f) g` of every continuation `Eis` of the Eisenstein series of
Kazhdan and Patterson is meromorphic on the common domain `U` of the continuation. Meromorphy of
`ν ↦ Eis ν f g` for each `g` separately does not pass through the integral over
`N(K) \ N(𝔸_K)`; what passes is a continuation with bounds uniform on compact sets of the cover.
This module proves that `KPCoverSmoothSectionsStatement` implies the statement. The proof uses
only its first conjunct, `KPCoverSmoothEisensteinMeromorphicContinuation`: the continuation in
Fréchet form for the smooth finite-level sections on the Hilbert-symbol cover, which supplies
such bounds. Bernstein–Lapid, Theorem 2.3 (1) and the Corollary at the end of §8.6, is the model
for this conjunct for automorphic inducing data on the linear group; the finite cover and the
smooth sections that are not finite under the archimedean maximal compact subgroup are
extensions made in the hypothesis.

* `borelConstantTerm_eq_borelWhittakerDomainIntegral_one`: for a compatible continuous lift of
  `N(𝔸_K)`, the constant term of a continuous function left invariant under the rational points
  is its integral over the fundamental domain of `N(K)` in `N(𝔸_K)`.
* `isMeromorphicOn_borelConstantTerm_of_locallyUniform`: a family `Φ ν` of continuous left
  invariant functions, locally uniformly holomorphic at the points of an open dense set `Dom` and
  with local scalar denominators near every point, has a Borel constant term meromorphic on `Dom`.
* `KPContinuedConstantTermMeromorphyReductionStatement` and its proof
  `kpContinuedConstantTermMeromorphy_of_smoothSections`: `KPCoverSmoothSectionsStatement` implies
  `KPContinuedConstantTermMeromorphyStatement`.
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

section ConstantTerm

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- For a continuous lift `L` of `N(𝔸_K)` compatible with the block lifts of `U` and equal to `s`
on the rational points, and a covolume-one Haar measure `μA` on `𝔸_K`, the Borel constant term at
`g` of a continuous function `φ` left invariant under `s(GL_r(K))` is the integral of
`x ↦ φ(L(x) g)` over the fundamental domain of `N(K)` in `N(𝔸_K)`: the domain integral
`borelWhittakerDomainIntegral` with the trivial character. -/
theorem borelConstantTerm_eq_borelWhittakerDomainIntegral_one (U : UnipotentLiftFamily p s)
    (L : upperUnipotent r (Adeles K) →* E) (hLc : Continuous L) (hL : IsCompatibleBorelLift U L)
    (hLrat : ∀ x : upperUnipotent r K, L (rationalUpperUnipotent x) = s x.val)
    (μA : @Measure (Adeles K) (borel (Adeles K))) (hμA : IsCovolumeOneAdeleHaar μA)
    {φ : E → ℂ} (hφ : Continuous φ)
    (hφi : ∀ (x₀ : RationalGL K r) (g : E), φ (s x₀ * g) = φ g) (g : E) :
    borelConstantTerm U φ g = borelWhittakerDomainIntegral L 1 μA φ g := by
  rw [borelConstantTerm_eq_patternIntegral U L φ μA hμA hLc hφ hL hLrat
    (fun x g => by rw [hLrat]; exact hφi _ g) g]
  simp only [borelPatternIntegral, borelWhittakerDomainIntegral, AddChar.one_apply,
    Circle.coe_one, mul_one]

/-- **Meromorphy of the constant term under uniform bounds.** Let `Dom` be open and dense, and let
`Φ ν` be continuous and left invariant under `s(GL_r(K))` for `ν ∈ Dom`. Suppose that `Φ` is
locally uniformly holomorphic at the points of `Dom` near every point of `Dom`, and that near
every point `ν₀` some `d`, analytic at `ν₀` and not identically zero near `ν₀`, makes `d · Φ`
locally uniformly holomorphic at the points of `Dom`. Then for every `g` the Borel constant term
`ν ↦ borelConstantTerm U (Φ ν) g` is meromorphic with domain `Dom`, for a continuous lift `L` of
`N(𝔸_K)` compatible with `U` and equal to `s` on the rational points. -/
theorem isMeromorphicOn_borelConstantTerm_of_locallyUniform (U : UnipotentLiftFamily p s)
    (L : upperUnipotent r (Adeles K) →* E) (hLc : Continuous L) (hL : IsCompatibleBorelLift U L)
    (hLrat : ∀ x : upperUnipotent r K, L (rationalUpperUnipotent x) = s x.val)
    {m : ℕ} {Φ : (Fin m → ℂ) → E → ℂ} {Dom : Set (Fin m → ℂ)} (hDo : IsOpen Dom)
    (hDd : Dense Dom)
    (hreg : ∀ ν ∈ Dom, Continuous (Φ ν) ∧
      ∀ (x₀ : RationalGL K r) (g : E), Φ ν (s x₀ * g) = Φ ν g)
    (hhol : ∀ ν₀ ∈ Dom, IsLocallyUniformHolomorphicAt Φ Dom ν₀)
    (hden : ∀ ν₀ : Fin m → ℂ, ∃ d : (Fin m → ℂ) → ℂ, AnalyticAt ℂ d ν₀ ∧ ¬ d =ᶠ[𝓝 ν₀] 0 ∧
      IsLocallyUniformHolomorphicAt (fun ν g => d ν * Φ ν g) Dom ν₀)
    (g : E) :
    IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (fun ν => borelConstantTerm U (Φ ν) g) Dom := by
  obtain ⟨μA, hμA⟩ := exists_isCovolumeOneAdeleHaar K
  have hψ : Continuous (⇑(1 : AddChar (Adeles K) Circle)) := by
    have h1 : (⇑(1 : AddChar (Adeles K) Circle)) = fun _ => 1 := by
      funext x
      exact AddChar.one_apply x
    rw [h1]
    exact continuous_const
  have hCT : ∀ ν ∈ Dom,
      borelConstantTerm U (Φ ν) g = borelWhittakerDomainIntegral L 1 μA (Φ ν) g :=
    fun ν hν => borelConstantTerm_eq_borelWhittakerDomainIntegral_one U L hLc hL hLrat μA hμA
      (hreg ν hν).1 (hreg ν hν).2 g
  rw [isMeromorphicOn_iff]
  refine ⟨hDo, hDd, ?_, ?_⟩
  · intro ν₀ hν₀
    obtain ⟨W, hWo, hν₀W, H, heqH, hdiff, -, -⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral L hLc 1 hψ μA hμA (hhol ν₀ hν₀) hDd
        (fun ν hν => (hreg ν hν).1) g
    refine (DifferentiableAt.congr_of_eventuallyEq
      (hdiff.differentiableAt (hWo.mem_nhds hν₀W)) ?_).differentiableWithinAt
    filter_upwards [inter_mem (hWo.mem_nhds hν₀W) (hDo.mem_nhds hν₀)] with ν hν
    rw [hCT ν hν.2, heqH ν hν]
  · intro s₀
    obtain ⟨d, hda, hdne, hunif⟩ := hden s₀
    obtain ⟨W, hWo, hs₀W, H, heqH, hdiff, -, -⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral L hLc 1 hψ μA hμA hunif hDd
        (fun ν hν => continuous_const.mul (hreg ν hν).1) g
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (hWo.mem_nhds hs₀W) hda.eventually_analyticAt)
    refine ⟨Metric.ball s₀ ε₁, Metric.isOpen_ball,
      (convex_ball s₀ ε₁).isConnected (Metric.nonempty_ball.2 hε₁), Metric.mem_ball_self hε₁, d,
      fun ν => borelWhittakerDomainIntegral L 1 μA (H ν) g, ?_, ?_,
      hdiff.mono fun z hz => (hball hz).1, ?_⟩
    · intro z hz
      exact (hball hz).2.differentiableAt.differentiableWithinAt
    · by_contra hcon
      apply hdne
      filter_upwards [Metric.ball_mem_nhds s₀ hε₁] with z hz
      by_contra h
      exact hcon ⟨z, hz, h⟩
    · intro z hz
      rw [hCT z hz.1, ← borelWhittakerDomainIntegral_const_mul,
        heqH z ⟨(hball hz.2).1, hz.1⟩]

end ConstantTerm

section Frechet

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


end Frechet

/-- The continuation statements for the smooth finite-level sections on the Hilbert-symbol cover
(`KPCoverSmoothSectionsStatement`) imply the meromorphy of the Borel constant term of every
continuation of the Kazhdan–Patterson Eisenstein series
(`KPContinuedConstantTermMeromorphyStatement`). -/
def KPContinuedConstantTermMeromorphyReductionStatement : Prop :=
  KPCoverSmoothSectionsStatement.{u} → KPContinuedConstantTermMeromorphyStatement.{u}

set_option maxHeartbeats 1600000 in
/-- The first conjunct `KPCoverSmoothEisensteinMeromorphicContinuation` of
`KPCoverSmoothSectionsStatement`, in its Fréchet form, gives, near every parameter, a
denominator and a numerator bounded on compact sets of the cover; on the domain `U` it makes the
continuation continuous, left invariant and locally uniformly holomorphic. The constant term,
an integral over a fundamental domain contained in a compact set, is then meromorphic on `U`
(`isMeromorphicOn_borelConstantTerm_of_locallyUniform`). -/
theorem kpContinuedConstantTermMeromorphy_of_smoothSections :
    KPContinuedConstantTermMeromorphyReductionStatement.{u} := by
  intro hSmooth K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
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
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
  intro ω l hω hl Eis U hEis hmer f hf g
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
  refine isMeromorphicOn_borelConstantTerm_of_locallyUniform _ L hLc hL hLrat hUo hUd ?_
    (fun ν₀ hν₀ => (hreg ν₀ hν₀).2) ?_ g
  · intro ν hν
    obtain ⟨hcont, hi⟩ := (hreg ν hν).1
    rw [range_kpCoverRationalLift] at hi
    exact ⟨hcont, fun x g => hi (σ x) ⟨x, rfl⟩ g⟩
  · intro ν₀
    obtain ⟨a, ha₀, hane, W, hWo, hν₀W, -, H, hH, hbound, -, hnum⟩ := hloc ν₀
    exact ⟨a, ha₀, hane, W, hWo.mem_nhds hν₀W, H, hH, hbound, hnum⟩

end Langlands.KazhdanPatterson
