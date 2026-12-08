import Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.GenuineBorelAverageComparison

/-!
# The Borel constant term of the continued series on all smooth sections, from the Fréchet form

`kpCoverSmoothConstantTerm_of_eisensteinMeromorphicContinuation` derives the Borel constant-term
formula `KPCoverSmoothConstantTerm` for the continued Eisenstein series of the adelic
Kazhdan–Patterson cover from the meromorphic continuation in Fréchet form on all sections,
`KPCoverSmoothEisensteinMeromorphicContinuation` (Bernstein–Lapid, Theorem 2.3 (1) and the
Corollary of §8.6). `kpCoverSmoothConstantTermStatement_of_smoothSections` is the resulting
implication `KPCoverSmoothSectionsStatement → KPCoverSmoothConstantTermStatement`.

The Fréchet form supplies, near every parameter, a scalar denominator `a` and numerators
holomorphic in the parameter and bounded on compact sets of the cover. The Borel constant term of
a continuous function invariant under the rational upper unitriangular matrices is its integral
over a measurable fundamental domain with compact closure. The numerators are bounded on the
image of that compact closure, so the constant term carries these local presentations over:
`ν ↦ C_B(EP ν)(g)` is meromorphic with the domain of holomorphy of `EP`. The intertwining
side is meromorphic on the common domain of the `M' w`, and the two sides agree in the range of
absolute convergence by Kazhdan–Patterson, Proposition II.1.2. The identity theorem for
meromorphic functions gives the equality on the common domain.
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

open KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction

/-! ### Analytic lemmas -/

section Analytic

/-- An `R`-regular parameter is `R'`-regular for `R' ≤ R`. -/
private theorem IsKPRegularParameter.mono {r : ℕ} {R R' : ℝ} {ν : Fin r → ℂ} (h : R' ≤ R)
    (hν : IsKPRegularParameter R ν) : IsKPRegularParameter R' ν :=
  fun i j hij => lt_of_le_of_lt h (hν i j hij)

/-- Two continuations of the same Eisenstein series agree where both are holomorphic: they agree
with the series for sufficiently regular parameters, a nonempty open set. -/
private theorem eq_of_isKPEisensteinContinuation {K : Type u} [Field K] [NumberField K] {r : ℕ}
    {E : Type v} [Group E] {p : E →* AdelicGL K r} {series : (E → ℂ) → E → ℂ}
    {f : E → ℂ} {Φ Ψ : (Fin r → ℂ) → E → ℂ} {U V : Set (Fin r → ℂ)}
    (hΦ : IsKPEisensteinContinuation p series f Φ)
    (hΨ : IsKPEisensteinContinuation p series f Ψ)
    (hmerΦ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U)
    (hmerΨ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Ψ ν g) V) :
    ∀ ν ∈ U, ν ∈ V → Φ ν = Ψ ν := by
  obtain ⟨a, ha⟩ := hΦ
  obtain ⟨b, hb⟩ := hΨ
  intro ν hν hν'
  funext g
  obtain ⟨z₀, -, hz₀⟩ :=
    exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter (fun _ : Fin r => (0 : ℝ)) (max a b)
  refine (hmerΦ g).eq_of_eqOn_isOpen (hmerΨ g)
    (isOpen_setOf_isKPRegularParameter (max a b)) ⟨z₀, hz₀⟩ ?_ ν hν hν'
  intro z hz _ _
  have hF := isFlatBorelFamily_flatBorelFamily p f
  change Φ z g = Ψ z g
  rw [ha z (hz.mono (le_max_left a b)) _ hF, hb z (hz.mono (le_max_right a b)) _ hF]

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

/-- On the domain of holomorphy the quotient by a uniform denominator is locally uniformly
holomorphic, and its values retain continuity and left invariance from the numerator. -/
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

/-- An entire scalar function is meromorphic with domain of holomorphy the whole space. -/
private theorem isMeromorphicOn_univ_of_differentiable {m : ℕ} {f : (Fin m → ℂ) → ℂ}
    (hf : Differentiable ℂ f) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f univ := by
  rw [isMeromorphicOn_iff]
  exact ⟨isOpen_univ, dense_univ, hf.differentiableOn, fun s₀ =>
    ⟨univ, isOpen_univ, isConnected_univ, mem_univ _, fun _ => 1, f, differentiableOn_const 1,
      ⟨s₀, mem_univ _, one_ne_zero⟩, hf.differentiableOn, fun s _ => one_mul (f s)⟩⟩

/-- The Weyl action on the parameter is complex linear, hence entire. -/
private theorem differentiable_kpWeylParameter {r : ℕ} (w : Equiv.Perm (Fin r)) :
    Differentiable ℂ (kpWeylParameter w) :=
  differentiable_pi.mpr fun i => differentiable_apply (w⁻¹ i)

end Analytic

/-! ### The constant term as a domain integral -/

section Domain

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]

/-- The pattern integral of `φ` is the domain integral with the trivial character. -/
private theorem borelPatternIntegral_eq_borelWhittakerDomainIntegral
    (l : upperUnipotent r (Adeles K) →* E) (m : @Measure (Adeles K) (borel (Adeles K)))
    (φ : E → ℂ) (g : E) :
    borelPatternIntegral l φ m g = borelWhittakerDomainIntegral l 1 m φ g := by
  simp [borelPatternIntegral, borelWhittakerDomainIntegral]

end Domain

/-! ### The reduction -/

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  (ε : rootsOfUnity n K →* ℂˣ)
  [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (NormalizedTwoCocycle.Extension.projection
      ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (haar : @Measure (Adeles K) (borel (Adeles K)))

set_option quotPrecheck false

local notation "𝒟" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "𝒮" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "ℬ" =>
  kpNumberFieldUnipotentLiftFamily 𝒟 hOpen hπ 𝒮
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

set_option maxHeartbeats 1600000 in
/-- **The reduction.** The meromorphic continuation in Fréchet form of the Eisenstein series on
all sections (`KPCoverSmoothEisensteinMeromorphicContinuation`) and a covolume-one Haar measure
give the Borel constant-term formula `KPCoverSmoothConstantTerm` on the common domain of the
continuations. -/
theorem kpCoverSmoothConstantTerm_of_eisensteinMeromorphicContinuation
    (hhaar : IsCovolumeOneAdeleHaar haar)
    (hE : KPCoverSmoothEisensteinMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen
      hπ) :
    KPCoverSmoothConstantTerm hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar := by
  dsimp only [KPCoverSmoothConstantTerm]
  let _top := (𝒟).adelicTopology
  have : CompactSpace (AdeleQuotient K) := Langlands.Global.compactSpace_adeleQuotient K
  intro ω l hω hl f hf EP DP hEPmer hEP M' DM hM'mer hM' ν hνP hνM g
  have := (𝒟).adelic_isTopologicalGroup hOpen
  have : WeaklyLocallyCompactSpace (𝒟).cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph 𝒟 hOpen hπ)
  have hproj : Continuous (kpCoverProjection 𝒟) :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp
      (kpNumberFieldAdelicProjection_continuous 𝒟 hOpen hπ)
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsmooth
  let ρ₀ : MatrixRepresentation (kpLinearScheme K r) (Fin r) := 𝟙 (kpLinearScheme K r)
  have hρ₀ : IsClosedSubgroup ρ₀ := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  obtain ⟨N, ρ₁, hN, hρ₁, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ₀ hρ₀ hsmooth hcalc
  -- The Fréchet continuation and the scalar continuation `EP` agree where both are holomorphic.
  obtain ⟨Ψ, V, hΨ⟩ := hE ω l hω hl
  obtain ⟨hΨcont, hΨmer, hΨFr⟩ := hΨ f hf
  have heq := eq_of_isKPEisensteinContinuation hEP hΨcont hEPmer hΨmer
  have hloc := exists_uniformDenominator_of_frechet hproj hEPmer (hΨmer 1).1 (hΨmer 1).2.1 heq
    (hΨFr ρ₁ hN hρ₁ hsmooth hcalc)
  have hDPo : IsOpen DP := (hEPmer 1).1
  have hDPd : Dense DP := (hEPmer 1).2.1
  have hEPc (x : (𝒟).cocycle.Extension) : ContinuousOn (fun ν => EP ν x) DP :=
    ((isMeromorphicOn_iff.mp (hEPmer x)).2.2.1).continuousOn
  have hreg (ν₀ : Fin r → ℂ) (hν₀ : ν₀ ∈ DP) :
      (Continuous (EP ν₀) ∧
        IsLeftInvariantUnder (kpCoverRationalLift 𝒟 𝒮).range (EP ν₀)) ∧
        IsLocallyUniformHolomorphicAt EP DP ν₀ := by
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc ν₀
    exact regular_of_uniformDenominator hWo hν₀W hDPo hDPd hν₀ ha hane hEPc hH hbound hprop hnum
  -- The constant term of a continuous rationally invariant function is a domain integral.
  obtain ⟨Lf, hLc, hLcompat, hLrat⟩ := exists_continuous_compatibleBorelLift 𝒟 hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) 𝒮
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
  have hψ : Continuous ((1 : AddChar (Adeles K) Circle) : Adeles K → Circle) := by
    simpa using (continuous_one : Continuous (1 : Adeles K → Circle))
  have hCT (φ : (𝒟).cocycle.Extension → ℂ) (hφc : Continuous φ)
      (hφi : IsLeftInvariantUnder (kpCoverRationalLift 𝒟 𝒮).range φ)
      (x : (𝒟).cocycle.Extension) :
      borelConstantTerm ℬ φ x = borelWhittakerDomainIntegral Lf 1 haar φ x := by
    rw [← borelPatternIntegral_eq_borelWhittakerDomainIntegral]
    refine borelConstantTerm_eq_patternIntegral ℬ Lf φ haar hhaar hLc hφc hLcompat hLrat ?_ x
    intro a y
    rw [hLrat a]
    rw [range_kpCoverRationalLift] at hφi
    exact hφi _ ⟨a.val, rfl⟩ y
  -- The left side is meromorphic with the domain of holomorphy of `EP`.
  have hLdiff : DifferentiableOn ℂ (fun ν => borelConstantTerm ℬ (EP ν) g) DP := by
    intro ν₀ hν₀
    obtain ⟨W, hWo, hν₀W, H, hEq, hdiff, -, -⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral Lf hLc 1 hψ haar hhaar
        (hreg ν₀ hν₀).2 hDPd (fun ν hν => (hreg ν hν).1.1) g
    have hev : (fun ν => borelConstantTerm ℬ (EP ν) g) =ᶠ[𝓝 ν₀]
        fun ν => borelWhittakerDomainIntegral Lf 1 haar (H ν) g := by
      filter_upwards [(hWo.inter hDPo).mem_nhds ⟨hν₀W, hν₀⟩] with ν hν
      rw [hCT _ (hreg ν hν.2).1.1 (hreg ν hν.2).1.2, hEq ν hν]
    exact ((hdiff.differentiableAt (hWo.mem_nhds hν₀W)).congr_of_eventuallyEq
      hev).differentiableWithinAt
  have hLmer : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => borelConstantTerm ℬ (EP ν) g) DP := by
    rw [isMeromorphicOn_iff]
    refine ⟨hDPo, hDPd, hLdiff, fun s₀ => ?_⟩
    obtain ⟨a, -, hane, W, hWo, hs₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc s₀
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hWo s₀ hs₀W
    have hBW : Metric.ball s₀ δ ⊆ W := hδW
    have hne : ∃ z ∈ Metric.ball s₀ δ, a z ≠ 0 := by
      by_contra! hzero
      exact hane (Filter.mem_of_superset (Metric.ball_mem_nhds s₀ hδ) hzero)
    have hHint : DifferentiableOn ℂ (fun ν => borelWhittakerDomainIntegral Lf 1 haar (H ν) g) W :=
      differentiableOn_borelWhittakerDomainIntegral Lf hLc 1 hψ haar hhaar hWo hH hbound
        (fun ν hν => (hprop ν hν).1) (by rw [inter_self]; exact subset_closure) g
    refine ⟨Metric.ball s₀ δ, Metric.isOpen_ball, (convex_ball s₀ δ).isConnected
      ⟨s₀, Metric.mem_ball_self hδ⟩, Metric.mem_ball_self hδ, a,
      fun ν => borelWhittakerDomainIntegral Lf 1 haar (H ν) g, ha.mono hBW, hne,
      hHint.mono hBW, fun z hz => ?_⟩
    rw [hCT _ (hreg z hz.1).1.1 (hreg z hz.1).1.2, ← borelWhittakerDomainIntegral_const_mul]
    congr 1
    funext x
    exact hnum z ⟨hBW hz.2, hz.1⟩ x
  -- The right side is meromorphic on the common domain of the continued intertwining operators.
  let t₀ := (exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection 𝒟 g)).choose
  let DMall : Set (Fin r → ℂ) := ⋂ w, DM w
  have hDMo : IsOpen DMall := isOpen_iInter_of_finite fun w => (hM'mer w g).1
  have hDMd : Dense DMall := dense_iInter_of_isOpen (fun w => (hM'mer w g).1)
    (fun w => (hM'mer w g).2.1)
  have hterm (w : Equiv.Perm (Fin r)) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
      (fun ν => borelHeightCharacter (kpWeylParameter w ν) t₀ * M' w ν g) DMall := by
    have hh : Differentiable ℂ (fun ν => borelHeightCharacter (kpWeylParameter w ν) t₀) :=
      (differentiable_borelHeightCharacter t₀).comp (differentiable_kpWeylParameter w)
    exact ((isMeromorphicOn_univ_of_differentiable hh).mul (hM'mer w g)).restrict_domain hDMo hDMd
      fun z hz => ⟨mem_univ z, mem_iInter.mp hz w⟩
  have hRmer : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
      (fun ν => ∑ w : Equiv.Perm (Fin r),
        flatBorelFamily (kpNumberFieldAdelicProjection 𝒟) (M' w ν) (kpWeylParameter w ν) g)
      DMall :=
    isMeromorphicOn_sum Finset.univ hDMo hDMd fun w _ => hterm w
  -- The two sides agree in the range of absolute convergence.
  obtain ⟨a₀, ha₀⟩ := hEP
  choose RM hRM using hM'
  let R₁ : ℝ := max a₀ (∑ w, |RM w|)
  have hRM_le (w : Equiv.Perm (Fin r)) : RM w ≤ R₁ :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun w => |RM w|)
      (fun w _ => abs_nonneg _) (Finset.mem_univ w)).trans (le_max_right _ _))
  obtain ⟨hSo, hSne⟩ := isOpen_kpEisensteinConvergenceSet_inter_regular l R₁
  have hF := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection 𝒟) f
  refine hLmer.eq_of_eqOn_isOpen hRmer hSo hSne ?_ ν hνP (mem_iInter.mpr hνM)
  rintro z ⟨hzconv, hzreg⟩ - -
  change borelConstantTerm ℬ (EP z) g = _
  rw [ha₀ z (hzreg.mono (le_max_left _ _)) _ hF]
  have hexp := (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily 𝒟 c hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) 𝒮
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor) haar hhaar hω hl
    hf hF hzconv g).2
  refine hexp.trans (Finset.sum_congr rfl fun w _ => ?_)
  exact hRM w z (hzreg.mono (hRM_le w)) _ hF g t₀
    (exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection 𝒟 g)).choose_spec

end WeilHilbertSymbol

/-- The Fréchet continuation on all sections implies the Borel constant-term formula on all
sections: `KPCoverSmoothSectionsStatement → KPCoverSmoothConstantTermStatement`. -/
def KPCoverSmoothConstantTermReductionStatement : Prop :=
  KPCoverSmoothSectionsStatement.{u} → KPCoverSmoothConstantTermStatement.{u}

/-- The first clause of `KPCoverSmoothSectionsStatement`, the meromorphic continuation in
Fréchet form on all sections, gives `KPCoverSmoothConstantTermStatement`. -/
theorem kpCoverSmoothConstantTermStatement_of_smoothSections :
    KPCoverSmoothConstantTermReductionStatement.{u} := by
  intro hSmooth K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε haar hε hhaar
  exact WeilHilbertSymbol.kpCoverSmoothConstantTerm_of_eisensteinMeromorphicContinuation hζ c hc ρ
    hJ s hs hcoeff hTor ε hOpen hπ haar hhaar
    (hSmooth K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar).1

end Langlands.KazhdanPatterson
