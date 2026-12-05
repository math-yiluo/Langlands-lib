import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularOperator
import Langlands.Representation.Plancherel.DynamicCommonLeviCompactBaseChange
import Langlands.Representation.Plancherel.ActualCommonLeviCompactTensorBaseChange
import Langlands.Representation.Plancherel.RationalOperatorClearing

/-! # Values of the compact operators from a pole-clearing presentation -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types true

universe u uV uW

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open DynamicCommonLeviComposition DynamicOppositeStandardIntertwining
open DynamicOppositeCanonicalScalar (parameterProjection_continuous)
open UnramifiedOperatorFamily

open private compactOperatorAt modulusParameter oppositeCoefficient compactOperatorIdentityEval
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G


local notation "dynamicLevi" => DynamicOppositeStandardIntertwining.levi
local notation "dynamicRadical" => DynamicOppositeStandardIntertwining.radical
local notation "dynamicParabolic" => DynamicOppositeStandardIntertwining.parabolic

section Operators

variable (χ ψ : Cochar) (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hψK : ∀ g : rationalPoints G, ∃ p : dynamicParabolic ψ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (ψ' : Cochar) (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : dynamicParabolic ψ', ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
  (A : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ))

local notation "X" => unramifiedCharacters (normCharacters χ)
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
local notation "Ω" => pairFullDomainRegion χ K hK ψ hψ ψ' A
local notation "V₀" => CompactInductionPicture (commonDecomposition χ ψ hψ) K A
local notation "V₁" => CompactInductionPicture (commonDecomposition χ ψ' hψ') K A
local notation "J" => DynamicCommonLeviCompact.compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A
local notation "J₀" => compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A
local notation "Pair" => ActualCommonLeviTensor.ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A
local notation "Lχ" => parameterScheme χ
local notation "hpχ" => parameterProjection_continuous χ
local notation "hLχ" => parameterScheme_isConnectedReductive χ hG

/-- A continuation from an open convergence region agrees with a full-domain
continuation wherever both are regular. -/
theorem pair_continuedOperator_eq_fullDomain
    (p : RationalOperatorContinuationData Ω J) (q : Pair)
    {z : X} (hq : z ∈ q.regularRegion) (hp : z ∈ p.regularRegion) :
    q.presentation.continuedOperator ⟨z, hq⟩ = p.continuedOperator ⟨z, hp⟩ := by
  have he := rationalOperatorContinuationData_natural Lχ hpχ hLχ
    q.presentation p LinearMap.id LinearMap.id q.isOpen_region q.nonempty_region
    subset_rfl q.converges (fun _ _ => by rw [LinearMap.comp_id, LinearMap.id_comp]; rfl)
    ⟨z, hq, hp⟩
  simpa only [LinearMap.comp_id, LinearMap.id_comp] using he.symm

/-- Two continuations from open convergence regions agree wherever both are regular. -/
theorem pair_continuedOperator_eq_pair
    (p : RationalOperatorContinuationData Ω J) (q₁ q₂ : Pair)
    {z : X} (h₁ : z ∈ q₁.regularRegion) (h₂ : z ∈ q₂.regularRegion) :
    q₁.presentation.continuedOperator ⟨z, h₁⟩ = q₂.presentation.continuedOperator ⟨z, h₂⟩ := by
  have hden : q₂.presentation.denominator ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := q₂.nonempty_region
    exact q₂.presentation.denominator_nonzero ⟨x, hx⟩ (by rw [h0]; rfl)
  have hdense : Dense q₂.regularRegion :=
    rationalUnramifiedRegular_dense_nonzero Lχ hpχ hLχ _ hden
  have hO : IsOpen (q₁.region ∩ q₂.regularRegion) :=
    q₁.isOpen_region.inter q₂.presentation.regularRegion_isOpen
  have hneO : (q₁.region ∩ q₂.regularRegion).Nonempty :=
    hdense.inter_open_nonempty _ q₁.isOpen_region q₁.nonempty_region
  have hsub : q₁.region ∩ q₂.regularRegion ⊆ q₁.regularRegion ∩ q₂.regularRegion :=
    fun x hx => ⟨q₁.presentation.subset_regularRegion hx.1, hx.2⟩
  let f (x : ↥(q₁.regularRegion ∩ q₂.regularRegion)) : V₀ →ₗ[ℂ] V₁ :=
    q₁.presentation.continuedOperator ⟨x.val, x.property.1⟩
  let g (x : ↥(q₁.regularRegion ∩ q₂.regularRegion)) : V₀ →ₗ[ℂ] V₁ :=
    q₂.presentation.continuedOperator ⟨x.val, x.property.2⟩
  have he := rationalUnramifiedOperator_eq_of_eqOn_isOpen Lχ hpχ hLχ hO hneO hsub f g
    (q₁.presentation.continuedOperator_rational.restrict Set.inter_subset_left)
    (q₂.presentation.continuedOperator_rational.restrict Set.inter_subset_right) (by
      intro x hx
      have hxΩ : x ∈ Ω := q₁.converges hx.1
      have hxp : x ∈ p.regularRegion := p.subset_regularRegion hxΩ
      calc q₁.presentation.continuedOperator ⟨x, (hsub hx).1⟩
          = J ⟨x, hxΩ⟩ := (q₁.presentation.continuedOperator_agrees ⟨x, hx.1⟩).trans rfl
        _ = p.continuedOperator ⟨x, hxp⟩ := (p.continuedOperator_agrees ⟨x, hxΩ⟩).symm
        _ = q₂.presentation.continuedOperator ⟨x, (hsub hx).2⟩ :=
          (pair_continuedOperator_eq_fullDomain χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A p q₂ _
            hxp).symm)
  exact he ⟨z, h₁, h₂⟩

/-- The selected compact operator is the value of any continuation from an open convergence
region that is regular at the parameter. -/
theorem compactOperatorAt_eq_pairValue
    (p : RationalOperatorContinuationData Ω J) (q : Pair) {z : X} (hq : z ∈ q.regularRegion) :
    J₀ z = q.presentation.continuedOperator ⟨z, hq⟩ := by
  classical
  by_cases hz : z ∈ Ω
  · rw [compactOperatorAt_eq_pair χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A p q
      (p.subset_regularRegion hz) hq]
  rw [compactOperatorAt, dite_eq_right hz]
  have hp : ∃ q' : Pair, z ∈ q'.regularRegion := ⟨q, hq⟩
  rw [dite_eq_left hp]
  exact pair_continuedOperator_eq_pair χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A p hp.choose q
    hp.choose_spec hq

/-- **The continuation with a clearing denominator.** Let `p` continue the compact integral on
its full domain, let `D` be a nonempty open subset of that domain, and let `c • num = den • N`
with `c ≠ 0` and `N` polynomial. On `D ∩ {c ≠ 0}` the integral is continued by `N / c`. -/
def clearingPair (p : RationalOperatorContinuationData Ω J)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    (c : Rχ) (hc : c ≠ 0) (N : X → V₀ →ₗ[ℂ] V₁)
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
    (hclear : ∀ z, c.val z • p.numerator z = p.denominator.val z • N z) : Pair where
  modulus := hδ
  region := D ∩ {x | c.val x ≠ 0}
  isOpen_region := hD.inter (isOpen_ne_fun (continuous_unramifiedRegularFunction _ c)
    continuous_const)
  nonempty_region := by
    have hdense := rationalUnramifiedRegular_dense_nonzero Lχ hpχ hLχ c hc
    exact hdense.inter_open_nonempty D hD hne
  converges := fun x hx => hDΩ hx.1
  presentation :=
    { denominator := c
      denominator_nonzero := fun x => x.property.2
      numerator := N
      polynomial := hN
      clears := fun x => by
        have hxΩ : x.val ∈ Ω := hDΩ x.property.1
        have hden : p.denominator.val x.val ≠ 0 := p.denominator_nonzero ⟨x.val, hxΩ⟩
        have h1 := hclear x.val
        rw [p.clears ⟨x.val, hxΩ⟩, smul_comm] at h1
        exact (smul_right_injective _ hden h1).symm }

/-- **The selected operator from a clearing presentation.** If `c • num = den • N` for a
full-domain continuation and `c(z) ≠ 0`, then the selected compact operator at `z` is
`c(z)⁻¹ • N(z)`. -/
theorem compactOperatorAt_eq_of_clearing (p : RationalOperatorContinuationData Ω J)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    (c : Rχ) (hc : c ≠ 0) (N : X → V₀ →ₗ[ℂ] V₁)
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
    (hclear : ∀ z, c.val z • p.numerator z = p.denominator.val z • N z)
    {z : X} (hz : c.val z ≠ 0) :
    J₀ z = (c.val z)⁻¹ • N z := by
  have h := compactOperatorAt_eq_pairValue χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A p
    (clearingPair χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A p hD hne hDΩ c hc N hN hclear)
    (z := z) hz
  exact h.trans rfl

variable {A} {B : SmoothRep.{0, u, uW} ℂ (dynamicLevi χ)}
  (τ : unramifiedCharacters (normCharacters χ))
  (e : (ActualCommonLeviTensor.twistObject χ τ A).representation.Equiv B.representation)

set_option maxHeartbeats 3200000 in
/-- **Clearing presentations under a twist of the inducing representation.** Let `e` identify
the twist of `A` by `τ` with `B`, and let `c • num = den • N` for a full-domain continuation on
`A`. Wherever `c(τ y) ≠ 0`, the selected compact operator on `B` at `y` is
`c(τ y)⁻¹ • E₁ ∘ N(τ y) ∘ E₀⁻¹`, for the compact base-change equivalences `E₀`, `E₁` of `e`. -/
theorem compactOperatorAt_baseChange_eq_of_clearing
    (p : RationalOperatorContinuationData Ω J)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    (c : Rχ) (hc : c ≠ 0) (N : X → V₀ →ₗ[ℂ] V₁)
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
    (hclear : ∀ z, c.val z • p.numerator z = p.denominator.val z • N z)
    {y : X} (hy : c.val (τ * y) ≠ 0) :
    compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B y =
      (c.val (τ * y))⁻¹ •
        ((DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ e).toLinearMap ∘ₗ
          N (τ * y) ∘ₗ
            (DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ e).symm.toLinearMap) := by
  let t := unramifiedParameterTranslation (normCharacters χ) τ
  let E₀ := DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ e
  let E₁ := DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ e
  let pB := DynamicCommonLeviCompact.compactContinuation_baseChange χ hG K hK ψ hψ hψK ψ' hψ'
    hψ'K hδ τ e p
  let cB := unramifiedRegularTranslation (normCharacters χ) τ c
  have hcB : cB ≠ 0 := fun h0 =>
    hc ((unramifiedRegularTranslation (normCharacters χ) τ).injective
      (h0.trans (map_zero _).symm))
  let NB : X → CompactInductionPicture (commonDecomposition χ ψ hψ) K B →ₗ[ℂ]
      CompactInductionPicture (commonDecomposition χ ψ' hψ') K B :=
    fun z => E₁.toLinearMap ∘ₗ N (τ * z) ∘ₗ E₀.symm.toLinearMap
  have hNB : IsPolynomialOperatorOn Set.univ (fun z => NB z.val) := by
    intro v
    obtain ⟨n, b, w, hw⟩ := hN (E₀.symm v)
    refine ⟨n, fun i => unramifiedRegularTranslation (normCharacters χ) τ (b i),
      fun i => E₁ (w i), fun z => ?_⟩
    change E₁.toLinearMap (N (τ * z.val) (E₀.symm v)) = _
    have h1 : N (τ * z.val) (E₀.symm v) = ∑ i, (b i).val (τ * z.val) • w i :=
      hw ⟨τ * z.val, Set.mem_univ _⟩
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => E₁.toLinearMap.map_smul _ _
  have hclearB : ∀ z, cB.val z • pB.numerator z = pB.denominator.val z • NB z := by
    intro z
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun (hclear (τ * z)) (E₀.symm v)
    simp only [LinearMap.smul_apply] at hv
    change c.val (τ * z) • E₁ (p.numerator (τ * z) (E₀.symm v)) =
      p.denominator.val (τ * z) • E₁ (N (τ * z) (E₀.symm v))
    rw [show c.val (τ * z) • E₁ (p.numerator (τ * z) (E₀.symm v)) =
        E₁ (c.val (τ * z) • p.numerator (τ * z) (E₀.symm v)) from (map_smul E₁ _ _).symm, hv,
      map_smul]
  have hDB : IsOpen (t ⁻¹' D) := hD.preimage t.continuous
  have hneB : (t ⁻¹' D).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨t.symm x, by simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply]⟩
  have hDBΩ : t ⁻¹' D ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' B := fun z hz =>
    (DynamicCommonLeviCompact.pairFullDomainRegion_baseChange_iff χ K hK ψ hψ ψ' τ e z).mp
      (hDΩ hz)
  exact compactOperatorAt_eq_of_clearing χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B pB hDB hneB hDBΩ
    cB hcB NB hNB hclearB hy

set_option maxHeartbeats 400000 in
/-- **Both compact operators through a chart base change.** Let `e` identify the twist of `A`
by `τ` with `B`, and let `c₀ • num = den • N₀` and `c₁ • num = den • N₁` be clearing
presentations of full-domain continuations on `A` and on its smooth contragredient. Wherever
`c₀(τ y)` and `c₁(τ⁻¹ y')` are nonzero, the tensor product of the selected operators on `B` at
`y` and on its contragredient at `y'`, composed with the chart base change of the source
parabolic, is `(c₀(τ y) c₁(τ⁻¹ y'))⁻¹` times the chart base change of the target parabolic
composed with `N₀(τ y) ⊗ N₁(τ⁻¹ y')`. -/
theorem tensorMap_compactOperatorAt_chartBaseChange
    (p₀ : RationalOperatorContinuationData Ω J)
    {D₀ : Set X} (hD₀ : IsOpen D₀) (hne₀ : D₀.Nonempty) (hD₀Ω : D₀ ⊆ Ω)
    (c₀ : Rχ) (hc₀ : c₀ ≠ 0) (N₀ : X → V₀ →ₗ[ℂ] V₁)
    (hN₀ : IsPolynomialOperatorOn Set.univ (fun z => N₀ z.val))
    (hclear₀ : IsClearing p₀ c₀ N₀)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' A.contragredient)
      (DynamicCommonLeviCompact.compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A.contragredient))
    {D₁ : Set X} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' A.contragredient)
    (c₁ : Rχ) (hc₁ : c₁ ≠ 0)
    (N₁ : X → CompactInductionPicture (commonDecomposition χ ψ hψ) K A.contragredient →ₗ[ℂ]
      CompactInductionPicture (commonDecomposition χ ψ' hψ') K A.contragredient)
    (hN₁ : IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val))
    (hclear₁ : IsClearing p₁ c₁ N₁)
    {y y' : X} (hy : c₀.val (τ * y) ≠ 0) (hy' : c₁.val (τ⁻¹ * y') ≠ 0) :
    (TensorProduct.map (compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B y)
        (compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B.contragredient y')) ∘ₗ
      ActualCommonLeviCompactTensor.chartBaseChange χ K hK ψ hψ τ e =
    ((c₀.val (τ * y))⁻¹ * (c₁.val (τ⁻¹ * y'))⁻¹) •
      ((ActualCommonLeviCompactTensor.chartBaseChange χ K hK ψ' hψ' τ e) ∘ₗ
        TensorProduct.map (N₀ (τ * y)) (N₁ (τ⁻¹ * y'))) := by
  have h₀ := compactOperatorAt_baseChange_eq_of_clearing χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ τ e
    p₀ hD₀ hne₀ hD₀Ω c₀ hc₀ N₀ hN₀ hclear₀ hy
  have h₁ := compactOperatorAt_baseChange_eq_of_clearing χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ
    (A := A.contragredient) τ⁻¹ (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e)
    p₁ hD₁ hne₁ hD₁Ω c₁ hc₁ N₁ hN₁ hclear₁ hy'
  have hJ : ∀ f : V₀, compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B y
      (DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ e f) =
      (c₀.val (τ * y))⁻¹ •
        DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ e (N₀ (τ * y) f) := by
    intro f
    refine (congrArg (fun L => L (DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ e f))
      h₀).trans ?_
    exact congrArg (fun v => (c₀.val (τ * y))⁻¹ •
      DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ e (N₀ (τ * y) v))
      ((DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ e).symm_apply_apply f)
  have hJ' : ∀ f' : CompactInductionPicture (commonDecomposition χ ψ hψ) K A.contragredient,
      compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B.contragredient y'
        (DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ⁻¹
          (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e) f') =
      (c₁.val (τ⁻¹ * y'))⁻¹ •
        DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ⁻¹
          (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e) (N₁ (τ⁻¹ * y') f') := by
    intro f'
    refine (congrArg (fun L => L (DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ⁻¹
      (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e) f')) h₁).trans ?_
    exact congrArg (fun v => (c₁.val (τ⁻¹ * y'))⁻¹ •
      DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ⁻¹
        (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e) (N₁ (τ⁻¹ * y') v))
      ((DynamicCommonLeviCompact.compactBaseChange χ K hK ψ hψ τ⁻¹
        (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e)).symm_apply_apply f')
  apply TensorProduct.ext'
  intro f f'
  have hL : ((TensorProduct.map (compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B y)
        (compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B.contragredient y')) ∘ₗ
      ActualCommonLeviCompactTensor.chartBaseChange χ K hK ψ hψ τ e) (f ⊗ₜ[ℂ] f') =
      ((c₀.val (τ * y))⁻¹ •
        DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ e (N₀ (τ * y) f)) ⊗ₜ[ℂ]
      ((c₁.val (τ⁻¹ * y'))⁻¹ •
        DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ⁻¹
          (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e) (N₁ (τ⁻¹ * y') f')) :=
    (congrArg (TensorProduct.map (compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B y)
        (compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ B.contragredient y'))
      (ActualCommonLeviCompactTensor.chartBaseChange_tmul χ K hK ψ hψ τ e f f')).trans
      ((TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (· ⊗ₜ[ℂ] ·) (hJ f) (hJ' f')))
  have hR : (((c₀.val (τ * y))⁻¹ * (c₁.val (τ⁻¹ * y'))⁻¹) •
      ((ActualCommonLeviCompactTensor.chartBaseChange χ K hK ψ' hψ' τ e) ∘ₗ
        TensorProduct.map (N₀ (τ * y)) (N₁ (τ⁻¹ * y')))) (f ⊗ₜ[ℂ] f') =
      ((c₀.val (τ * y))⁻¹ * (c₁.val (τ⁻¹ * y'))⁻¹) •
        (DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ e (N₀ (τ * y) f) ⊗ₜ[ℂ]
          DynamicCommonLeviCompact.compactBaseChange χ K hK ψ' hψ' τ⁻¹
            (ActualCommonLeviCompactTensor.dualBaseChangeEquiv χ τ e) (N₁ (τ⁻¹ * y') f')) :=
    congrArg (fun t => ((c₀.val (τ * y))⁻¹ * (c₁.val (τ⁻¹ * y'))⁻¹) • t)
      (ActualCommonLeviCompactTensor.chartBaseChange_tmul χ K hK ψ' hψ' τ e
        (N₀ (τ * y) f) (N₁ (τ⁻¹ * y') f'))
  exact hL.trans ((TensorProduct.smul_tmul_smul _ _ _ _).trans hR.symm)

end Operators

section Coefficient

open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviCompactTensor (compactFiber dualBaseChangeEquiv)

variable (χ : Cochar) (K : OpenSubgroup (rationalPoints G))
  (hK : IsCompact (K : Set (rationalPoints G))) (P' : ParabolicPresentation χ K)
  {A : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ)} {B : SmoothRep.{0, u, uW} ℂ (dynamicLevi χ)}

/-- **The opposite coefficient under a twist of the inducing representation.** If `a`
identifies the twist of `A` by `τ` with `B`, then evaluating the base change of a compact
tensor at the identity and taking its coefficient at `m` multiplies the coefficient for `A` by
the value of the twisting character at `m`. -/
theorem compactOppositeCoefficientAt_baseChange
    (τ : unramifiedCharacters (normCharacters χ))
    (a : (ActualCommonLeviTensor.twistObject χ τ A).representation.Equiv B.representation)
    (m : dynamicLevi χ) (x : compactFiber χ K P'.cocharacter P'.centralizer_eq A) :
    compactOppositeCoefficientAt χ K P' B m
        (TensorProduct.map
          (DynamicCommonLeviCompact.compactBaseChange χ K hK P'.cocharacter P'.centralizer_eq
            τ a).toLinearMap
          (DynamicCommonLeviCompact.compactBaseChange χ K hK P'.cocharacter P'.centralizer_eq
            τ⁻¹ (dualBaseChangeEquiv χ τ a)).toLinearMap x) =
      ((parameterTransport χ τ).val m : ℂ) * compactOppositeCoefficientAt χ K P' A m x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | tmul f f' =>
      rw [TensorProduct.map_tmul]
      let u := Induction.eval _ _ f (1 : K)
      let l := Induction.eval _ _ f' (1 : K)
      change (Induction.eval _ _ f' (1 : K)).val
          (a.symm (B.representation m (a (Induction.eval _ _ f (1 : K))))) =
        ((parameterTransport χ τ).val m : ℂ) *
          (Induction.eval _ _ f' (1 : K)).val (A.representation m (Induction.eval _ _ f (1 : K)))
      have hint : a ((ActualCommonLeviTensor.twistObject χ τ A).representation m u) =
          B.representation m (a u) :=
        Representation.IntertwiningMap.isIntertwining _ _ a.toIntertwiningMap m u
      rw [← hint]
      change l.val (a.toLinearEquiv.symm (a.toLinearEquiv
          ((ActualCommonLeviTensor.twistObject χ τ A).representation m u))) = _
      rw [LinearEquiv.symm_apply_apply]
      change l.val (((parameterTransport χ τ).val m : ℂ) • A.representation m u) = _
      rw [map_smul, smul_eq_mul]

/-- `compactOppositeCoefficientAt_baseChange` in terms of `chartBaseChange`. -/
theorem compactOppositeCoefficientAt_chartBaseChange
    (τ : unramifiedCharacters (normCharacters χ))
    (a : (ActualCommonLeviTensor.twistObject χ τ A).representation.Equiv B.representation)
    (m : dynamicLevi χ) (x : compactFiber χ K P'.cocharacter P'.centralizer_eq A) :
    compactOppositeCoefficientAt χ K P' B m
        (ActualCommonLeviCompactTensor.chartBaseChange χ K hK P'.cocharacter P'.centralizer_eq
          τ a x) =
      ((parameterTransport χ τ).val m : ℂ) * compactOppositeCoefficientAt χ K P' A m x :=
  compactOppositeCoefficientAt_baseChange χ K hK P' τ a m x

end Coefficient

section Formula

open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviCompactTensor (compactFiber compactTensorEquiv dualBaseChangeEquiv
  chartBaseChange)

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P P' : ParabolicPresentation χ K)
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ P.cocharacter P.centralizer_eq) (radical_isClosed P.cocharacter)
    (commonDecomposition χ P'.cocharacter P'.centralizer_eq) (radical_isClosed P'.cocharacter))
  {A B : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ)}

local notation "X" => unramifiedCharacters (normCharacters χ)
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)

set_option maxHeartbeats 3200000 in
/-- **The opposite coefficient from a chart base change and clearing presentations.** Let `a`
identify the twist of `A` by `τ` with `B`, and let the compact chart of `w` be the chart base
change along `a` of a vector `x` of the compact fiber of `A`. Let `c₀ • num = den • N₀` and
`c₁ • num = den • N₁` be clearing presentations of full-domain continuations of the forward
integrals on `A` and on its contragredient. Wherever `c₀(τ y)` and `c₁(τ⁻¹ z⁻¹)` are nonzero,
the opposite coefficient of `w` at `m`, with input parameter `z` and operator parameter `y`, is
`τ(m) (c₀(τ y) c₁(τ⁻¹ z⁻¹))⁻¹` times the compact coefficient of
`(N₀(τ y) ⊗ N₁(τ⁻¹ z⁻¹)) x` for `A`. -/
theorem oppositeCoefficient_eq_of_chartBaseChange
    (τ : X) (a : (ActualCommonLeviTensor.twistObject χ τ A).representation.Equiv B.representation)
    (p₀ : RationalOperatorContinuationData
      (pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A)
      (DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
        P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A))
    {D₀ : Set X} (hD₀ : IsOpen D₀) (hne₀ : D₀.Nonempty)
    (hD₀Ω : D₀ ⊆ pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A)
    (c₀ : Rχ) (hc₀ : c₀ ≠ 0)
    (N₀ : X → CompactInductionPicture (commonDecomposition χ P.cocharacter P.centralizer_eq) K A
      →ₗ[ℂ] CompactInductionPicture (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K A)
    (hN₀ : IsPolynomialOperatorOn Set.univ (fun z => N₀ z.val))
    (hclear₀ : IsClearing p₀ c₀ N₀)
    (p₁ : RationalOperatorContinuationData
      (pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A.contragredient)
      (DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
        P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient))
    {D₁ : Set X} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆
      pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A.contragredient)
    (c₁ : Rχ) (hc₁ : c₁ ≠ 0)
    (N₁ : X → CompactInductionPicture (commonDecomposition χ P.cocharacter P.centralizer_eq) K
        A.contragredient →ₗ[ℂ]
      CompactInductionPicture (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K
        A.contragredient)
    (hN₁ : IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val))
    (hclear₁ : IsClearing p₁ c₁ N₁)
    (z y : X) (w : ActualCommonLeviTensor.coefficientFiber χ P.cocharacter P.centralizer_eq B z)
    (x : compactFiber χ K P.cocharacter P.centralizer_eq A)
    (hw : compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa B z w =
      chartBaseChange χ K hK P.cocharacter P.centralizer_eq τ a x)
    (hy : c₀.val (τ * y) ≠ 0) (hz : c₁.val (τ⁻¹ * z⁻¹) ≠ 0) (m : dynamicLevi χ) :
    oppositeCoefficient χ hG K hK P P' hδ B z y w m =
      ((parameterTransport χ τ).val m : ℂ) *
        (((c₀.val (τ * y))⁻¹ * (c₁.val (τ⁻¹ * z⁻¹))⁻¹) *
          compactOppositeCoefficientAt χ K P' A m
            (TensorProduct.map (N₀ (τ * y)) (N₁ (τ⁻¹ * z⁻¹)) x)) := by
  have h1 := oppositeCoefficient_eq_compactValue χ hG K hK P P' hδ B z y w m
  have h2 := LinearMap.congr_fun (tensorMap_compactOperatorAt_chartBaseChange χ P.cocharacter
    P.centralizer_eq hG K hK P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ τ a
    p₀ hD₀ hne₀ hD₀Ω c₀ hc₀ N₀ hN₀ hclear₀ p₁ hD₁ hne₁ hD₁Ω c₁ hc₁ N₁ hN₁ hclear₁ hy hz) x
  have h3 := compactOppositeCoefficientAt_chartBaseChange χ K hK P' τ a m
    (TensorProduct.map (N₀ (τ * y)) (N₁ (τ⁻¹ * z⁻¹)) x)
  refine h1.trans ?_
  refine (congrArg (compactOppositeCoefficientAt χ K P' B m)
    ((congrArg (TensorProduct.map
      (compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
        P'.centralizer_eq P'.iwasawa hδ B y)
      (compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa P'.cocharacter
        P'.centralizer_eq P'.iwasawa hδ B.contragredient z⁻¹)) hw).trans h2)).trans ?_
  refine ((compactOppositeCoefficientAt χ K P' B m).map_smul _ _).trans ?_
  rw [smul_eq_mul, LinearMap.comp_apply, h3]
  ring

set_option maxHeartbeats 3200000 in
/-- `oppositeCoefficient_eq_of_chartBaseChange` at a unitary input parameter, with the compact
chart of `w` read through `unitaryChart`. -/
theorem oppositeCoefficient_eq_of_unitaryChart
    (τ : X) (a : (ActualCommonLeviTensor.twistObject χ τ A).representation.Equiv B.representation)
    (p₀ : RationalOperatorContinuationData
      (pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A)
      (DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
        P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A))
    {D₀ : Set X} (hD₀ : IsOpen D₀) (hne₀ : D₀.Nonempty)
    (hD₀Ω : D₀ ⊆ pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A)
    (c₀ : Rχ) (hc₀ : c₀ ≠ 0)
    (N₀ : X → CompactInductionPicture (commonDecomposition χ P.cocharacter P.centralizer_eq) K A
      →ₗ[ℂ] CompactInductionPicture (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K A)
    (hN₀ : IsPolynomialOperatorOn Set.univ (fun z => N₀ z.val))
    (hclear₀ : IsClearing p₀ c₀ N₀)
    (p₁ : RationalOperatorContinuationData
      (pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A.contragredient)
      (DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
        P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient))
    {D₁ : Set X} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆
      pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A.contragredient)
    (c₁ : Rχ) (hc₁ : c₁ ≠ 0)
    (N₁ : X → CompactInductionPicture (commonDecomposition χ P.cocharacter P.centralizer_eq) K
        A.contragredient →ₗ[ℂ]
      CompactInductionPicture (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K
        A.contragredient)
    (hN₁ : IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val))
    (hclear₁ : IsClearing p₁ c₁ N₁)
    (z : unitaryUnramifiedCharacters (normCharacters χ)) (y : X)
    (w : ActualCommonLeviCoherence.fiber χ B K P z)
    (x : compactFiber χ K P.cocharacter P.centralizer_eq A)
    (hw : ActualConjugateLeviCoherence.unitaryChart χ hG B K hK P z w =
      chartBaseChange χ K hK P.cocharacter P.centralizer_eq τ a x)
    (hy : c₀.val (τ * y) ≠ 0)
    (hz : c₁.val (τ⁻¹ * (ActualCommonLeviV3.unitaryParameter χ z)⁻¹) ≠ 0) (m : dynamicLevi χ) :
    oppositeCoefficient χ hG K hK P P' hδ B (ActualCommonLeviV3.unitaryParameter χ z) y w m =
      ((parameterTransport χ τ).val m : ℂ) *
        (((c₀.val (τ * y))⁻¹ * (c₁.val (τ⁻¹ * (ActualCommonLeviV3.unitaryParameter χ z)⁻¹))⁻¹) *
          compactOppositeCoefficientAt χ K P' A m
            (TensorProduct.map (N₀ (τ * y)) (N₁ (τ⁻¹ * (ActualCommonLeviV3.unitaryParameter χ z)⁻¹)) x)) :=
  oppositeCoefficient_eq_of_chartBaseChange χ hG K hK P P' hδ τ a p₀ hD₀ hne₀ hD₀Ω c₀ hc₀ N₀ hN₀
    hclear₀ p₁ hD₁ hne₁ hD₁Ω c₁ hc₁ N₁ hN₁ hclear₁ (ActualCommonLeviV3.unitaryParameter χ z) y w x
    hw hy hz m

end Formula

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
