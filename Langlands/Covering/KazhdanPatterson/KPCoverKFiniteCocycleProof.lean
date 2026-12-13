import Langlands.Covering.KazhdanPatterson.KPCoverKFiniteSectionsProof
import Langlands.Covering.KazhdanPatterson.KPCoverKFiniteConstantTermProof
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceReduction
import Langlands.Covering.CentralCoverEisensteinTheorem
import Langlands.Covering.KazhdanPatterson.KPCoverKFiniteCocycleStatement
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleReduction
import Langlands.Covering.KazhdanPatterson.KPContinuedIntertwiningEvaluation
import Langlands.Analysis.ContinuousLinearMapJointEvaluation

/-! # The intertwining cocycle on compact-finite sections -/

noncomputable section

universe u

open Filter Topology MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic Langlands.GroupScheme
open scoped Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- Even where the chosen coefficients have poles, a holomorphic value of the continued
intertwiner belongs to the span of the fixed sections of its finite expansion. -/
theorem IsKPIntertwiningContinuation.mem_span_of_expansion
    {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type*} [Group E]
    {p : E →* AdelicGL K r} {I : (E → ℂ) → E → ℂ} {w : Equiv.Perm (Fin r)} {f : E → ℂ}
    {M : (Fin r → ℂ) → E → ℂ} {U : Set (Fin r → ℂ)}
    (hc : IsKPIntertwiningContinuation p I w f M)
    (hM : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) U)
    {k : ℕ} {ψ : Fin k → E → ℂ} {a : Fin k → (Fin r → ℂ) → ℂ} {D : Set (Fin r → ℂ)}
    (ha : ∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (a i) D)
    (he : IsKPIntertwiningContinuation p I w f (fun ν g => ∑ i, a i ν * ψ i g))
    (ν : Fin r → ℂ) (hν : ν ∈ U) : M ν ∈ Submodule.span ℂ (Set.range ψ) := by
  classical
  -- For an empty expansion no hypothesis controls D.
  let W := if Nonempty (Fin k) then D else Set.univ
  have hw : IsOpen W ∧ Dense W := by
    unfold W
    split
    · next h => exact ⟨(ha h.some).1, (ha h.some).2.1⟩
    · exact ⟨isOpen_univ, dense_univ⟩
  have hs (g : E) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun z => ∑ i, a i z * ψ i g) W := by
    apply isMeromorphicOn_sum Finset.univ (f := fun i z => a i z * ψ i g) hw.1 hw.2
    intro i _
    rw [show W = D from ite_eq_left ⟨i⟩]
    exact (ha i).mul_const _
  have hcm : ContinuousAt M ν := continuousAt_pi.mpr fun g =>
    ((isMeromorphicOn_iff.mp (hM g)).2.2.1.differentiableAt ((hM g).1.mem_nhds hν)).continuousAt
  have hn : (𝓝[W] ν).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hw.2 ν)
  let V := Submodule.span ℂ (Set.range ψ)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  apply V.closed_of_finiteDimensional.mem_of_tendsto (hcm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := W)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hM 1).1.mem_nhds hν)] with z hz hu
  rw [IsKPIntertwiningContinuation.eq hM hs hc he z hu hz]
  have h : (∑ i, a i z • ψ i) ∈ V := V.sum_mem fun i _ =>
    V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  rw [show (fun g => ∑ i, a i z * ψ i g) = ∑ i, a i z • ψ i by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  exact h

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
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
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
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (haar : @Measure (Adeles K) (borel (Adeles K)))

local notation "𝒟" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "𝒮" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "𝓕ₖ" => kpArchimedeanFiniteEisensteinSections 𝒟 𝒮 c hOpen hπ
  (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
  (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
local notation "𝒳" => IsKPNumberFieldEisensteinCharacter hζ c hc ρ hJ s hs hcoeff hTor ε
local notation "𝒫" => kpNumberFieldAdelicProjection 𝒟
local notation "ℬ" =>
  kpNumberFieldUnipotentLiftFamily 𝒟 hOpen hπ 𝒮
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
local notation "ℐ" => fun (w : Equiv.Perm (Fin r)) =>
  @borelIntertwiningIntegral K _ _ r _ _ (𝒟).adelicTopology 𝒫 𝒮 ℬ haar w

/-- Composition is continuous on the common regular domain. The second operator only
needs to be given on compact-finite sections. -/
theorem continuousAt_kpCoverKFiniteComposition
    (hhaar : IsCovolumeOneAdeleHaar haar)
    (hExp : KPCoverIntertwiningMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar)
    (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ)
    (hω : 𝒳 ω) (hl : IsKPEisensteinExponent 𝒟 c ω l)
    (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ)
    (hconj : IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁)
    (w' : Equiv.Perm (Fin r)) (f : (𝒟).cocycle.Extension → ℂ) (hf : f ∈ 𝓕ₖ ω)
    (M₁ : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (D₁ : Set (Fin r → ℂ))
    (hM₁ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₁ ν g) D₁)
    (hM₁c : IsKPIntertwiningContinuation 𝒫 (ℐ w) w f M₁)
    (MQ : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
    (DQ : Set (Fin r → ℂ))
    (hMQ : ∀ h ∈ 𝓕ₖ ω₁, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => MQ h ν g) DQ)
    (hMQc : ∀ h ∈ 𝓕ₖ ω₁, IsKPIntertwiningContinuation 𝒫 (ℐ w') w' h (MQ h))
    (ν₀ : Fin r → ℂ) (hν₀ : ν₀ ∈ D₁) (hwν₀ : kpWeylParameter w ν₀ ∈ DQ)
    (g : (𝒟).cocycle.Extension) :
    ContinuousAt (fun ν => MQ (M₁ ν) (kpWeylParameter w ν) g) ν₀ := by
  let := (𝒟).adelicTopology
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hσ := kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  obtain rfl : ω₁ = kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω ω₁).mp hconj
  let ω₁ := kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω
  have hl₁ := IsKPEisensteinExponent.weyl 𝒟 c 𝒮 hσ hl w
  have hχ₁ : IsKPEisensteinCharacter 𝒟 c 𝒮 ε ω₁ :=
    IsKPEisensteinCharacter.weyl 𝒟 c 𝒮 hσ hOpen hω w
  have hmem := (mem_kpArchimedeanFiniteEisensteinSections 𝒟 𝒮 c hOpen hπ hA hσ).mp hf
  obtain ⟨k, ψ, a, D, hψ, ha, he⟩ := hExp ω l hω hl w ω₁ hconj f hmem.1 hmem.2
  let V := Submodule.span ℂ (Set.range ψ)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  have hV : V ≤ 𝓕ₖ ω₁ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (mem_kpArchimedeanFiniteEisensteinSections 𝒟 𝒮 c hOpen hπ hA hσ).mpr (hψ i)
  let X := Fin (Module.finrank ℂ V) → ℂ
  let b := (Module.finBasis ℂ V).equivFun
  let j := V.subtype.comp b.symm.toLinearMap
  have hj (v : X) : j v ∈ 𝓕ₖ ω₁ := hV (b.symm v).property
  have hj' (v : X) := ((mem_kpArchimedeanFiniteEisensteinSections 𝒟 𝒮 c hOpen hπ hA hσ).mp (hj v)).1
  have heval (x : (𝒟).cocycle.Extension) : Continuous (fun v => j v x) :=
    (continuous_apply x).comp j.continuous_of_finiteDimensional
  let F := kpContinuedIntertwiningEvaluation 𝒟 c hOpen hπ hA 𝒮 hσ haar hhaar hχ₁ hl₁ j hj'
    heval w' g (fun v => MQ (j v)) (fun v => hMQ _ (hj v)) (fun v => hMQc _ (hj v))
  have hF (v : X) : Continuous (fun z : DQ => F.val z v) := by
    simp only [F.property]
    exact ((isMeromorphicOn_iff.mp (hMQ _ (hj v) g)).2.2.1.continuousOn).domRestrict
  have hQ : IsOpen DQ := (hMQ _ (hj 0) g).1
  let : LocallyCompactSpace DQ := hQ.locallyCompactSpace
  have hJnt : Continuous (fun q : DQ × X => MQ (j q.2) q.1 g) := by
    simpa only [F.property] using Langlands.Analysis.continuous_jointEvaluation F.val hF
  let m (z : D₁) : V := ⟨M₁ z, hM₁c.mem_span_of_expansion hM₁ ha he z z.property⟩
  have hm : Continuous m := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x => ((isMeromorphicOn_iff.mp (hM₁ x)).2.2.1.continuousOn).domRestrict
  let cw := kpWeylParameterHomeomorph w
  let Dom := D₁ ∩ cw ⁻¹' DQ
  have hDom : IsOpen Dom := (hM₁ 1).1.inter (hQ.preimage cw.continuous)
  have hνDom : ν₀ ∈ Dom := ⟨hν₀, hwν₀⟩
  let pair (z : Dom) : DQ × X := (⟨cw z.val, z.property.2⟩, b (m ⟨z.val, z.property.1⟩))
  have hpair : Continuous pair :=
    ((cw.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      ((b.toLinearMap.continuous_of_finiteDimensional.comp hm).comp (continuous_subtype_val.subtype_mk _))
  have hcont : ContinuousOn (fun ν => MQ (M₁ ν) (kpWeylParameter w ν) g) Dom := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have H := hJnt.comp hpair
    simp only [Function.comp_def, pair, j, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at H
    exact H
  exact (hcont ν₀ hνDom).continuousAt (hDom.mem_nhds hνDom)

local notation "𝓕₀" => kpNumberFieldEisensteinSections hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
local notation "𝓕" => fun ω => {f ∈ 𝓕₀ ω | Langlands.Covering.CentralCover.IsInfiniteSubgroupFinite
  (kpCoverProjection 𝒟) (kpArchimedeanCompact K r) f}

/-- The cocycle on compact-finite sections from the common domains, functional equation,
constant term and finite expansions. -/
theorem kpCoverKFiniteIntertwiningCocycle_of_inputs
    (hEis : KPCoverKFiniteEisensteinMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ)
    (hInt : KPCoverKFiniteIntertwiningMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε
      hOpen hπ haar)
    (hFE : KPCoverKFiniteFunctionalEquation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar)
    (hCT : KPCoverKFiniteConstantTerm hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar)
    (hhaar : IsCovolumeOneAdeleHaar haar)
    (hExp : KPCoverIntertwiningMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar) :
    KPCoverKFiniteIntertwiningCocycle hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar := by
  let _ := (𝒟).adelicTopology
  let _ : CompactSpace (AdeleQuotient K) := Langlands.Global.compactSpace_adeleQuotient K
  have hσ := kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  intro ω l hω hl w ω₁ hω₁ w' f hf₀ M₁ D₁ hM₁ hM₁S₀ hM₁c M₂ D₂ hM₂ hM₂c MQ DQ hMQ hMQc ν₀ hν₀
    hwν₀
  have hm (χ : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (a : (𝒟).cocycle.Extension → ℂ) :
      a ∈ 𝓕ₖ χ ↔ a ∈ (𝓕) χ :=
    mem_kpArchimedeanFiniteEisensteinSections 𝒟 𝒮 c hOpen hπ
      (fun z => Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)) hσ
  have hf := (hm ω f).mp hf₀
  have hM₁S (z) (hz : z ∈ D₁) := (hm ω₁ _).mp (hM₁S₀ z hz)
  have hconj (u : Equiv.Perm (Fin r)) (ω' : kpPowerCenterPreimage 𝒟 c →* ℂˣ) :
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K u)) ω'
        (kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ u ω') :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ u ω' _).mpr rfl
  obtain rfl : ω₁ = kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω ω₁).mp hω₁
  set ω₁ := kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w ω with hω₁_def
  set ω₂ := kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ w' ω₁ with hω₂_def
  have hl₁ := IsKPEisensteinExponent.weyl 𝒟 c 𝒮 hσ hl w
  have hl₂ := IsKPEisensteinExponent.weyl 𝒟 c 𝒮 hσ hl₁ w'
  have hχ₁ : 𝒳 ω₁ := IsKPEisensteinCharacter.weyl 𝒟 c 𝒮 hσ hOpen hω w
  have hχ₂ : 𝒳 ω₂ := IsKPEisensteinCharacter.weyl 𝒟 c 𝒮 hσ hOpen hχ₁ w'
  have hc₀₂ : IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K (w' * w))) ω ω₂ := by
    have h := hconj (w' * w) ω
    rwa [kpEisensteinWeylCharacter_mul] at h
  -- Eisenstein families for `ω`, `ω₁`, `ω₂`
  obtain ⟨E₀, U₀, hE₀⟩ := hEis ω l hω hl
  obtain ⟨E₁, U₁, hE₁⟩ := hEis ω₁ _ hχ₁ hl₁
  obtain ⟨E₂, U₂, hE₂⟩ := hEis ω₂ _ hχ₂ hl₂
  -- intertwining families with values in the section spaces
  obtain ⟨N₀, V₀, hN₀⟩ := hInt ω l hω hl (w' * w) ω₂ hc₀₂
  obtain ⟨N₁, V₁, hN₁⟩ := hInt ω₁ _ hχ₁ hl₁ w' ω₂ (hconj w' ω₁)
  choose N₂ V₂ hN₂ using fun u : Equiv.Perm (Fin r) =>
    hInt ω₂ _ hχ₂ hl₂ u (kpEisensteinWeylCharacter 𝒟 c 𝒮 hσ u ω₂) (hconj u ω₂)
  -- open dense domains
  have h0 : (0 : (𝒟).cocycle.Extension → ℂ) ∈ (𝓕) ω :=
    (hm _ _).mp (Submodule.zero_mem _)
  have h1 : (0 : (𝒟).cocycle.Extension → ℂ) ∈ (𝓕) ω₁ :=
    (hm _ _).mp (Submodule.zero_mem _)
  have h2 : (0 : (𝒟).cocycle.Extension → ℂ) ∈ (𝓕) ω₂ :=
    (hm _ _).mp (Submodule.zero_mem _)
  have dD₁ := isOpen_dense_of_isMeromorphicOn hM₁
  have dD₂ := isOpen_dense_of_isMeromorphicOn hM₂
  have dDQ := isOpen_dense_of_isMeromorphicOn (hMQ 0 ((hm _ _).mpr h1))
  have dU₀ := isOpen_dense_of_isMeromorphicOn (hE₀ 0 h0).2.1
  have dU₁ := isOpen_dense_of_isMeromorphicOn (hE₁ 0 h1).2.1
  have dU₂ := isOpen_dense_of_isMeromorphicOn (hE₂ 0 h2).2.1
  have dV₀ := isOpen_dense_of_isMeromorphicOn (hN₀ 0 h0).1
  have dV₁ := isOpen_dense_of_isMeromorphicOn (hN₁ 0 h1).1
  have dV₂ (u : Equiv.Perm (Fin r)) := isOpen_dense_of_isMeromorphicOn (hN₂ u 0 h2).1
  -- the regular parameters for `ω₂`
  set l₂ : Fin r → ℝ := fun i => l (w⁻¹ (w'⁻¹ i)) with hl₂_def
  set R₂ : Set (Fin r → ℂ) := {μ | Function.Injective (fun i => l₂ i + (μ i).re)} with hR₂_def
  have dR₂ := kpExponentRegular_isOpen_dense l₂
  -- the good set
  set Q₂ : Set (Fin r → ℂ) := U₂ ∩ (⋂ u, V₂ u) ∩ R₂ with hQ₂_def
  have dQ₂ : IsOpen Q₂ ∧ Dense Q₂ := by
    have dV : IsOpen (⋂ u, V₂ u) ∧ Dense (⋂ u, V₂ u) :=
      ⟨isOpen_iInter_of_finite fun u => (dV₂ u).1,
        dense_iInter_of_isOpen (fun u => (dV₂ u).1) fun u => (dV₂ u).2⟩
    exact ⟨(dU₂.1.inter dV.1).inter dR₂.1,
      (dU₂.2.inter_of_isOpen_left dV.2 dU₂.1).inter_of_isOpen_left dR₂.2 (dU₂.1.inter dV.1)⟩
  set G : Set (Fin r → ℂ) := D₁ ∩ D₂ ∩ kpWeylParameter w ⁻¹' DQ ∩ U₀ ∩ V₀ ∩
    kpWeylParameter w ⁻¹' (U₁ ∩ V₁) ∩ kpWeylParameter (w' * w) ⁻¹' Q₂ with hG_def
  have dG : Dense G := by
    have i₁ := kpWeylParameter_preimage_isOpen_dense w dDQ
    have i₂ := kpWeylParameter_preimage_isOpen_dense w
      ⟨dU₁.1.inter dV₁.1, dU₁.2.inter_of_isOpen_left dV₁.2 dU₁.1⟩
    have i₃ := kpWeylParameter_preimage_isOpen_dense (w' * w) dQ₂
    have a₁ : IsOpen (D₁ ∩ D₂) ∧ Dense (D₁ ∩ D₂) :=
      ⟨dD₁.1.inter dD₂.1, dD₁.2.inter_of_isOpen_left dD₂.2 dD₁.1⟩
    have a₂ := And.intro (a₁.1.inter i₁.1) (a₁.2.inter_of_isOpen_left i₁.2 a₁.1)
    have a₃ := And.intro (a₂.1.inter dU₀.1) (a₂.2.inter_of_isOpen_left dU₀.2 a₂.1)
    have a₄ := And.intro (a₃.1.inter dV₀.1) (a₃.2.inter_of_isOpen_left dV₀.2 a₃.1)
    have a₅ := And.intro (a₄.1.inter i₂.1) (a₄.2.inter_of_isOpen_left i₂.2 a₄.1)
    exact a₅.2.inter_of_isOpen_left i₃.2 a₅.1
  -- the identity at the generic points
  have hgen : ∀ ν ∈ G, M₂ ν = MQ (M₁ ν) (kpWeylParameter w ν) := by
    rintro ν ⟨⟨⟨⟨⟨⟨hνD₁, hνD₂⟩, hνQ⟩, hνU₀⟩, hνV₀⟩, ⟨hμU₁, hμV₁⟩⟩, ⟨⟨hμ₂U₂, hμ₂V₂⟩, hμ₂R⟩⟩
    set μ := kpWeylParameter w ν with hμ_def
    set μ₂ := kpWeylParameter (w' * w) ν with hμ₂_def
    have hμ₂ : kpWeylParameter w' μ = μ₂ := (kpWeylParameter_mul w' w ν).symm
    rw [Set.mem_iInter] at hμ₂V₂
    have hM₁ν := hM₁S ν hνD₁
    -- functional equations
    have fe₁ : E₀ f ν = E₁ (M₁ ν) μ :=
      hFE ω l hω hl w ω₁ hω₁ f hf (E₀ f) U₀ (hE₀ f hf).2.1 (hE₀ f hf).1 M₁ D₁ hM₁ hM₁S hM₁c
        E₁ U₁ (fun h hh => (hE₁ h hh).2.1) (fun h hh => (hE₁ h hh).1) ν ⟨hνU₀, hνD₁⟩ hμU₁
    have fe₂ : E₀ f ν = E₂ (N₀ f ν) μ₂ :=
      hFE ω l hω hl (w' * w) ω₂ hc₀₂ f hf (E₀ f) U₀ (hE₀ f hf).2.1 (hE₀ f hf).1 (N₀ f) V₀
        (hN₀ f hf).1 (hN₀ f hf).2.1 (hN₀ f hf).2.2 E₂ U₂ (fun h hh => (hE₂ h hh).2.1)
        (fun h hh => (hE₂ h hh).1) ν ⟨hνU₀, hνV₀⟩ hμ₂U₂
    have fe₃ : E₁ (M₁ ν) μ = E₂ (N₁ (M₁ ν) μ) μ₂ := by
      rw [← hμ₂]
      exact hFE ω₁ _ hχ₁ hl₁ w' ω₂ (hconj w' ω₁) (M₁ ν) hM₁ν (E₁ (M₁ ν)) U₁ (hE₁ _ hM₁ν).2.1
        (hE₁ _ hM₁ν).1 (N₁ (M₁ ν)) V₁ (hN₁ _ hM₁ν).1 (hN₁ _ hM₁ν).2.1 (hN₁ _ hM₁ν).2.2 E₂ U₂
        (fun h hh => (hE₂ h hh).2.1) (fun h hh => (hE₂ h hh).1) μ ⟨hμU₁, hμV₁⟩ (hμ₂ ▸ hμ₂U₂)
    -- the two sections of `ω₂` with equal Eisenstein values at `μ₂`
    have hh₁ : N₀ f ν ∈ (𝓕) ω₂ := (hN₀ f hf).2.1 ν hνV₀
    have hh₂ : N₁ (M₁ ν) μ ∈ (𝓕) ω₂ := (hN₁ _ hM₁ν).2.1 μ hμV₁
    have hEeq : E₂ (N₀ f ν) μ₂ = E₂ (N₁ (M₁ ν) μ) μ₂ := fe₂.symm.trans (fe₁.trans fe₃)
    -- the identity term of the intertwining families of `ω₂`
    have hone : ∀ h ∈ (𝓕) ω₂, N₂ 1 h μ₂ = h := by
      intro h hh
      have hcont : IsKPIntertwiningContinuation 𝒫 (ℐ 1) 1 h (fun _ => h) := by
        refine ⟨0, fun z _ F hF g t ht => ?_⟩
        simp only
        rw [borelIntertwiningIntegral_one, hF z g t ht]
        congr 1
      exact IsKPIntertwiningContinuation.eq (hN₂ 1 h hh).1
        (fun g => isMeromorphicOn_const (h g)) (hN₂ 1 h hh).2.2 hcont μ₂ (hμ₂V₂ 1)
        (Set.mem_univ _)
    have hdet : N₂ 1 (N₀ f ν) μ₂ = N₂ 1 (N₁ (M₁ ν) μ) μ₂ := by
      refine kpWeylExpansion_one_eq_of_constantTerm 𝒟 c 𝒮 hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ
        hl₂ hμ₂R (N := fun u => N₂ u (N₀ f ν) μ₂) (N' := fun u => N₂ u (N₁ (M₁ ν) μ) μ₂)
        (fun u => ((hN₂ u _ hh₁).2.1 μ₂ (hμ₂V₂ u)).1) (fun u => ((hN₂ u _ hh₂).2.1 μ₂ (hμ₂V₂ u)).1)
        (fun g => ?_) (fun g => ?_) (congrArg (fun x => x) hEeq)
      · exact hCT ω₂ _ hχ₂ hl₂ _ hh₁.1 hh₁.2 (E₂ _) U₂ (hE₂ _ hh₁).2.1 (hE₂ _ hh₁).1
          (fun u => N₂ u (N₀ f ν)) V₂ (fun u => (hN₂ u _ hh₁).1) (fun u => (hN₂ u _ hh₁).2.2)
          μ₂ hμ₂U₂ hμ₂V₂ g
      · exact hCT ω₂ _ hχ₂ hl₂ _ hh₂.1 hh₂.2 (E₂ _) U₂ (hE₂ _ hh₂).2.1 (hE₂ _ hh₂).1
          (fun u => N₂ u (N₁ (M₁ ν) μ)) V₂ (fun u => (hN₂ u _ hh₂).1)
          (fun u => (hN₂ u _ hh₂).2.2) μ₂ hμ₂U₂ hμ₂V₂ g
    rw [hone _ hh₁, hone _ hh₂] at hdet
    -- comparison of the given continuations with the chosen families
    have u₂ : M₂ ν = N₀ f ν :=
      IsKPIntertwiningContinuation.eq hM₂ (hN₀ f hf).1 hM₂c (hN₀ f hf).2.2 ν hνD₂ hνV₀
    have uQ : MQ (M₁ ν) μ = N₁ (M₁ ν) μ :=
      IsKPIntertwiningContinuation.eq (hMQ _ (hM₁S₀ ν hνD₁)) (hN₁ _ hM₁ν).1 (hMQc _ (hM₁S₀ ν hνD₁))
        (hN₁ _ hM₁ν).2.2 μ hνQ hμV₁
    rw [u₂, uQ, hdet]
  -- passage to the limit at `ν₀`
  funext g
  have hcont₂ : ContinuousAt (fun ν => M₂ ν g) ν₀ :=
    ((isMeromorphicOn_iff.mp (hM₂ g)).2.2.1.differentiableAt
      (dD₂.1.mem_nhds hν₀.2)).continuousAt
  have hcontQ := continuousAt_kpCoverKFiniteComposition hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ
    haar hhaar hExp ω l hω hl w ω₁ hω₁ w' f hf₀ M₁ D₁ hM₁ hM₁c MQ DQ hMQ hMQc ν₀ hν₀.1 hwν₀ g
  exact eq_of_continuousAt_of_eqOn_dense dG (fun ν hν => congrFun (hgen ν hν) g) hcont₂ hcontQ

end WeilHilbertSymbol

/-- The compact-finite cocycle from common-domain continuation and the constant term. -/
theorem kpCoverKFiniteIntertwiningCocycle_of_sections
    (hS : KPCoverKFiniteSectionsStatement.{u}) (hCT : KPCoverKFiniteConstantTermStatement.{u}) :
    KPCoverKFiniteIntertwiningCocycleStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε haar hε hhaar
  obtain ⟨hE, hM, hFE, -⟩ := hS K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar
  have hInst := kpCoverEisensteinInstance_of_cover Langlands.Covering.CentralCover.coverEisensteinTheorem
    K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar
  exact WeilHilbertSymbol.kpCoverKFiniteIntertwiningCocycle_of_inputs hζ c hc ρ hJ s hs hcoeff
    hTor ε hOpen hπ haar hE hM hFE
    (hCT K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar) hhaar hInst.2.1

/-- The intertwining cocycle on archimedean compact-finite sections. -/
theorem kpCoverKFiniteIntertwiningCocycle : KPCoverKFiniteIntertwiningCocycleStatement.{u} :=
  kpCoverKFiniteIntertwiningCocycle_of_sections kpCoverKFiniteSections kpCoverKFiniteConstantTerm

end Langlands.KazhdanPatterson
