import Langlands.Covering.KazhdanPatterson.KPFixedCentreGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing

/-! # The prescribed covered central character at a finite place -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.Classification (HasScalarCharacter)

section Restriction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {V : Submodule ℂ (Lp ℂ 2 ν)}

/-- The nonzero intertwiner in the isotypy condition detects the scalar action
on an irreducible local representation. -/
theorem HasKPCentralAction.scalar_of_isotypic {G : Type*} [Group G]
    {W : Type*} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ G W}
    {j : G →* D.cocycle.Extension} (h : HasKPCentralAction ν hν Ω V)
    (hτ : IsKPL2RightTranslationIsotypic ν hν τ j V) (hi : τ.IsIrreducible)
    (z : G) (hz : j z ∈ Subgroup.center D.cocycle.Extension) (x : W) :
    τ z x = (Ω ⟨j z, hz⟩ : ℂ) • x := by
  obtain ⟨T, ⟨hV, hT⟩, hn⟩ := hτ.1
  let t : Representation.IntertwiningMap τ ((kpL2RightAction ν hν).comp j) :=
    ⟨T, fun g => LinearMap.ext (hT g)⟩
  have hinj : Function.Injective T := (Representation.IsIrreducible.injective_or_eq_zero t).resolve_right
    (fun ht => hn (congrArg Representation.IntertwiningMap.toLinearMap ht))
  apply hinj
  rw [hT, map_smul]
  exact h ⟨j z, hz⟩ _ (hV x)

end Restriction

/-- A central element of one factor commutes with the full restricted product
cover, by splitting off that factor. -/
theorem RestrictedProductCocycleData.localEmbedding_mem_center
    {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
    {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A) (i : ι)
    {z : (D.localCocycle i).Extension} (hz : z ∈ Subgroup.center (D.localCocycle i).Extension) :
    D.localEmbedding i z ∈ Subgroup.center D.cocycle.Extension := by
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨y, hy, a, rfl, _⟩ := D.exists_eq_localCommutant_mul_localEmbedding i x
  rw [mul_assoc, ← map_mul, Subgroup.mem_center_iff.mp hz a, map_mul, ← mul_assoc,
    ← D.mem_localCommutant.mp hy, mul_assoc]

section Finite
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r' : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "jᵥ" => kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs

/-- The finite idele of the transported unit uses the same inclusion as the
adelic scalar compatibility formula. Continuity and agreement on the dense
number field determine the inverse comparison of completions. -/
theorem finiteIdeleInclusion_of_completion_equiv
    (e : FiniteCompletion K v ≃+* Fᵥ) (he : Continuous e.symm)
    (heK : ∀ x : K, e (algebraMap K (FiniteCompletion K v) x) = algebraMap K Fᵥ x)
    (a : Fᵥˣ) :
    finiteIdeleInclusion K v (Units.map e.symm.toMonoidHom a) = kpPlaceIdeleInclusion (.inl v) a := by
  have hd : DenseRange (algebraMap K Fᵥ) := UniformSpace.Completion.denseRange_coe.comp
    (WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).symm.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)
  have hc' : Continuous (finitePlaceCompletionRingEquiv v) :=
    (finitePlaceCompletionRingHom_isometry v).continuous
  have heq : ⇑e.symm = ⇑(finitePlaceCompletionRingEquiv v) := by
    apply hd.equalizer he hc'
    funext x
    simp only [Function.comp_apply]
    rw [← heK x, RingEquiv.symm_apply_apply, heK x,
      finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
    rfl
  refine Eq.trans ?_ (kpPlaceIdeleInclusion_inl v a).symm
  exact congrArg (finiteIdeleInclusion K v) (Units.ext (congrFun heq a.val))

/-- The local centre maps to the adelic centre. -/
theorem kpFinitePlaceTwistedAdelicEmbedding_mem_center (z : Subgroup.center (σᵥ).Extension) :
    jᵥ z.val ∈ Subgroup.center (D₀).cocycle.Extension := by
  rw [kpFinitePlaceTwistedAdelicEmbedding, MonoidHom.comp_apply, kpFinitePlaceAdelicEmbedding_apply]
  apply RestrictedProductCocycleData.localEmbedding_mem_center
  rw [← Subgroup.map_center_eq (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm]
  refine ⟨_, ?_, rfl⟩
  rw [← Subgroup.map_center_eq (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ)]
  exact ⟨_, z.property, rfl⟩

/-- Restrict a character of the whole adelic centre to the centre of the
finite twisted cover used by the local character identity. -/
def kpFixedCentreRestriction (Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ) :
    Subgroup.center (σᵥ).Extension →* ℂˣ :=
  Ω.comp (((jᵥ).comp (Subgroup.center (σᵥ).Extension).subtype).codRestrict _
    (kpFinitePlaceTwistedAdelicEmbedding_mem_center hζ c hc ρ hJ s hs v))

local notation "Ωᵥ" => kpFixedCentreRestriction hζ c hc ρ hJ s hs v

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  {ε : rootsOfUnity n K →* ℂˣ} {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
  {Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ}

/-- The local action is by the actual restriction for any irreducible component. -/
theorem HasKPCentralAction.finite_scalar {ν : Measure (KPAutomorphicQuotient D₀ σ)}
    {hν : IsKPQuotientRightInvariant D₀ σ ν} {V : Submodule ℂ (Lp ℂ 2 ν)}
    {W : Type*} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ (σᵥ).Extension W}
    (h : HasKPCentralAction ν hν Ω V) (hτ : IsKPL2RightTranslationIsotypic ν hν τ jᵥ V)
    (hi : τ.IsIrreducible) : HasScalarCharacter τ (Subgroup.center _).subtype (Ωᵥ Ω) :=
  fun z x => h.scalar_of_isotypic hτ hi z.val
    (kpFinitePlaceTwistedAdelicEmbedding_mem_center hζ c hc ρ hJ s hs v z) x

/-- Genuineness of the restricted character in finite twisted coordinates. -/
theorem IsKPCompatibleCentralCharacter.finite_coefficient
    (h : IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω)
    (hε : Function.Injective ε) (a : rootsOfUnity n Fᵥ) :
    Ωᵥ Ω ⟨inl σᵥ a, (σᵥ).inl_mem_center a⟩ = (kpFinitePlaceCoefficientCharacter hζ v ε hε).val a := by
  have he : kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ (inl σᵥ a) = inl _ a := by
    apply NormalizedTwoCocycle.Extension.ext
    · change a * 1 = a
      rw [mul_one]
    · rfl
  refine Eq.trans ?_ (h.2.2.2.1 ((kpFinitePlaceCoefficientEquiv hζ v).symm a))
  apply congrArg Ω
  apply Subtype.ext
  change WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
    (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ (inl σᵥ a)) = _
  rw [he, WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl]

/-- Compatibility at scalar powers after restriction. -/
theorem IsKPCompatibleCentralCharacter.finite_power
    (h : IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω)
    (a : Fᵥˣ) (ha : scalarPowerLift σᵥ n a ∈ Subgroup.center (σᵥ).Extension) :
    Ωᵥ Ω ⟨_, ha⟩ = centralIdeleCharacter K ω (kpPlaceIdeleInclusion (.inl v) a) := by
  obtain ⟨_, he⟩ := h.2.2.2.2.2 (.inl v) a
  exact he

/-- Central-average matching specializes to the very character acting on
components of a subspace with the prescribed adelic central action. -/
theorem IsKPCompatibleCentralCharacter.finite_matching
    (h : IsKPCompatibleCentralCharacter hζ c hc ρ hJ s hs σ ε ω Ω)
    (hε : Function.Injective ε) (χ : Fᵥˣ →* ℂˣ)
    (hχ : ∀ a, χ a = centralIdeleCharacter K ω (kpPlaceIdeleInclusion (.inl v) a))
    [MeasurableSpace Fᵥˣ] [MeasurableSpace (Subgroup.center (σᵥ).Extension)]
    {μZ : Measure Fᵥˣ} {μZt : Measure (Subgroup.center (σᵥ).Extension)}
    {f : GeneralLinear (r' + 1) Fᵥ → ℂ} {ft : (σᵥ).Extension → ℂ}
    (hm : AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) μZ μZt χ f ft)
    (x : GeneralLinear (r' + 1) Fᵥ) (hx : JacquetLanglands.IsRegularSemisimple (x ^ n)) :
    KPHeckeIntegralIdentity σᵥ (glCentralAverage μZ χ f) (centerAverage μZt (Ωᵥ Ω) ft) x
      (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c x) :=
  hm (Ωᵥ Ω) (h.finite_coefficient hζ c hc ρ hJ s hs v hε)
    (fun a ha => (h.finite_power hζ c hc ρ hJ s hs v a ha).trans (hχ a).symm) x hx

end Finite
end Langlands.KazhdanPatterson
