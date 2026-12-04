import Langlands.Global.AdelicLeviLinearPairingZeroCoefficient
import Langlands.Global.AdelicNormOneLeviPairingWeight
import Langlands.Global.AdelicLeviTwistedPairingConvergence

/-! # Comparison of the weighted Levi continuation with the norm-one coefficient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical NNReal ENNReal

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces ArthurRelative Langlands.Analysis.Meromorphic
  InducedInnerProductIntegrable PositiveRealTorus Langlands.LinearAlgebra.RationalSpan

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "dk" => compactHaarProbability F G K hK.isCompact

set_option quotPrecheck false

local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "ωSpace" => V T →ₗ[ℝ] ℂ

local notation "Q[" P "]" => (Fam).finsetIndex P
local notation "M[" P "]" => (Fam).M Q[P]
local notation "low[" P "]" => (Fam).intrinsicStandardFamily Q[P]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "L[" P "," R "]" => (Fam).intrinsicStandardIndex Q[P] Q[(R).val] (lowerLeviFinsetIndex_le hG hi hν R)
local notation "pM[" P "," R "]" => (low[P]).p L[P,R]
local notation "Γ[" P "," R "]" => parabolicRationalNormOneSubgroup pM[P,R]
local notation "μR[" P "," R "]" => LeftCosetSpace.haarQuotientMeasure Γ[P,R]
  (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R])
local notation "Inv[" P "," f "]" => IsLeftInvariantUnder F G
  (parabolicQuotientSubgroup F ((Fam).p Q[P]) ((Fam).iU Q[P]) ((Fam).l Q[P])) f

set_option maxHeartbeats 3200000 in
/-- The uniform negative coroot estimate on the norm-one fundamental domain
also bounds the compact-averaged rational quotient kernel. -/
theorem exists_negativeCorootParameters_normOneLeviTerm {P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (R : P.powerset) (Tp : V T)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho)
    (hD : ∀ f : Points → ℂ, (Fam).IsAutomorphicOn hsmooth Kinf rho Q[R.val] f →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots), ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (L : ℝ), 0 ≤ L →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ L) →
        (∀ α ∈ R.val, τ ≤ eval T α (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ R.val Tp f (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * L) *
            Real.exp (-(n : ℝ) * ∑ α ∈ R.val, eval T α (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ}
    (hφ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] φ) (hψ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω ∈ negativeCorootParameters ν D B,
      Integrable (normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω) ((dk).prod μR[P,R]) := by
  have hRP : R.val ⊆ P := Finset.mem_powerset.mp R.property
  let hle := lowerLeviFinsetIndex_le hG hi hν R
  let := relativeLeviHaarQuotient_sFinite hG hi hν R.val P hle
  obtain ⟨B, hB, hbound⟩ := exists_lintegral_leviPairingKernel_le hG hi hν D hK hρ rho hsmooth hrho
    Kinf hP hRP hle Tp hD hφ hψ K hK.isCompact
  refine ⟨B, hB, fun ω hω => ?_⟩
  obtain ⟨C, hC, hCB⟩ := hbound ω hω
  let f (g : K) (m : normOneSubgroup F M[P]) := leviPairingKernel hG hi D hK hρ R.val P Tp ω φ ψ (incl[P] m.val) g.val
  have hφU := fun S (hSR : S ⊆ R.val) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (hSR.trans hRP) hφ.1).2
  have hψU := fun S (hSR : S ⊆ R.val) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (hSR.trans hRP) hψ.1).2
  have hfm : Measurable (fun z : K × normOneSubgroup F M[P] => f z.1 z.2) := by
    have h₁ := measurable_leviPairingKernel hG hi hν D hK hρ hRP hP Tp ω hφ.2.1.1.measurable
      hψ.2.1.1.measurable hφU hψU
    have h₂ : Measurable (fun z : K × normOneSubgroup F M[P] =>
        ((incl[P] z.2.val : Points), (z.1.val : Points))) :=
      (((incl[P]).continuous.measurable.comp measurable_subtype_coe).comp measurable_snd).prodMk
        (measurable_subtype_coe.comp measurable_fst)
    have h₃ := h₁.comp h₂
    exact h₃
  have hfinv (g : K) (r : normOneSubgroup F M[P]) (hr : r ∈ Γ[P,R]) (m : normOneSubgroup F M[P]) :
      f g (r * m) = f g m := by
    have h := (Fam).map_mem_rationalImage_of_mem_parabolicRationalNormOne hle hr
    rw [rationalImage_familyParabolic hG hi hν (hRP.trans hP)] at h
    simp only [f, Subgroup.coe_mul, map_mul]
    exact leviPairingKernel_rational_mul hG hi hν D hK hρ hRP hP Tp ω
      (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP hRP hφ.1).1
      (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP hRP hψ.1).1 h _ _
  let : LocallyCompactSpace (normOneSubgroup F M[P]) := (isClosed_normOneSubgroup F M[P]).locallyCompactSpace
  let : PolishSpace (normOneSubgroup F M[P]) := (isClosed_normOneSubgroup F M[P]).polishSpace
  let hΓ := isDiscrete_parabolicRationalNormOneSubgroup pM[P,R]
  have hfq : Measurable (normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω) :=
    LeftCosetSpace.measurable_out_of_invariant_prod hΓ f hfm hfinv
  refine ⟨hfq.aestronglyMeasurable, ?_⟩
  change (∫⁻ z, ‖normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω z‖ₑ ∂((dk).prod μR[P,R])) < ∞
  rw [lintegral_prod _ hfq.enorm.aemeasurable]
  refine (lintegral_mono (g := fun _ => C) fun g => ?_).trans_lt ?_
  · change (∫⁻ q : LeftCosetSpace Γ[P,R], ‖f g q.out‖ₑ ∂μR[P,R]) ≤ C
    have hmg := hfm.comp ((measurable_const (a := g)).prodMk (measurable_id (α := normOneSubgroup F M[P])))
    have hl := LeftCosetSpace.lintegral_discreteQuotientMeasure _ hΓ Measure.haar hmg.enorm
      (fun r hr m => congrArg (‖·‖ₑ) (hfinv g r hr m))
    simp only [Function.comp_apply, id] at hl
    rw [LeftCosetSpace.haarQuotientMeasure, hl]
    exact hCB g.val g.property
  · rwa [lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 5200000 in
private theorem weightedTermComparison {P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi)
    (J : Set Roots) (hJ : J = Q[P].val)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J))) [μM.IsHaarMeasure]
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (β : (Fin n → ℝ) → ℝ) (hβi : Integrable β) (hβm : Measurable β) :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ (R : P.powerset) (Tp : V T) (ω : ωSpace) {φ ψ : Points → ℂ},
      Continuous φ → Inv[P,φ] → Continuous ψ → Inv[P,ψ] →
      ∀ (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)),
        x + parameterConj F _ x' = 0 →
      let j := map F _ G (Standard.leviToParabolic i ν J ≫ Standard.parabolicHom i ν J)
      let l := map F _ _ (Standard.leviToParabolic i ν J)
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν J), ∀ z,
        φ (j a * z) = parameterPower F _ x (l a) * φ z) →
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν J), ∀ z,
        ψ (j a * z) = parameterPower F _ x' (l a) * ψ z) →
      Integrable (normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω) ((dk).prod μR[P,R]) →
      let quotientMeasure := leviParabolicQuotientMeasure i ν (R.val : Set Roots) J μM
      let weighted (g : K) (m : AdelicGroupPoints F (Standard.leviScheme i ν J)) :=
        (β (parameterCoordinates F _ e (characterLog F _ (l m))) : ℂ) *
          parameterPower F _ (-(x + parameterConj F _ x')) (l m) *
          leviPairingKernel hG hi D hK hρ R.val P Tp ω φ ψ (j m) g.val
      Integrable (fun z => weighted z.1 z.2.out) ((dk).prod quotientMeasure) ∧
      (∫ z, weighted z.1 z.2.out ∂((dk).prod quotientMeasure)) = (a : ℂ) * ((∫ y, β y) : ℂ) *
        ∫ z, normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω z ∂((dk).prod μR[P,R]) := by
  subst hJ
  let μM' : Measure (AdelicGroupPoints F M[P]) := μM
  have : μM'.IsHaarMeasure := inferInstanceAs μM.IsHaarMeasure
  obtain ⟨a, ha, heq⟩ := exists_leviWeightedTerm_eq_normOne hG hi hν D hK hρ P hP μM' e β hβi hβm
  refine ⟨a, ha, ?_⟩
  intro R Tp ω φ ψ hφc hφ hψc hψ x x' hxx' j l hφx hψx hint quotientMeasure weighted
  obtain ⟨hI, he⟩ := heq (Finset.mem_powerset.mp R.property) (lowerLeviFinsetIndex_le hG hi hν R)
    Tp ω hφc hφ hψc hψ x x' hxx' hφx hψx hint
  constructor
  · simp only [weighted, j, l, hxx', neg_zero, parameterPower_zero, mul_one]
    exact hI
  · simp only [weighted, j, l, hxx', neg_zero, parameterPower_zero, mul_one]
    exact he

set_option maxHeartbeats 4500000 in
/-- A continuation of the compact-averaged norm-one sum gives a continuation
of the weighted Levi integral. The scalar is fixed once the Haar measure,
coordinates and weight are fixed. -/
theorem exists_hasRegularizedLeviPairing_of_normOneContinuation {P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (P : Set Roots)))) [μM.IsHaarMeasure]
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (P : Set Roots)))
    (β : (Fin n → ℝ) → ℝ) (hβi : Integrable β) (hβm : Measurable β) :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ (Tp : V T) {φ ψ : Points → ℂ},
      Continuous φ → Inv[P,φ] → Continuous ψ → Inv[P,ψ] →
      ∀ (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (P : Set Roots))),
      x + parameterConj F _ x' = 0 →
      let j := map F _ G (Standard.leviToParabolic i ν (P : Set Roots) ≫ Standard.parabolicHom i ν (P : Set Roots))
      let l := map F _ _ (Standard.leviToParabolic i ν (P : Set Roots))
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν (P : Set Roots)), ∀ z,
        φ (j a * z) = parameterPower F _ x (l a) * φ z) →
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν (P : Set Roots)), ∀ z,
        ψ (j a * z) = parameterPower F _ x' (l a) * ψ z) →
      ∀ (C : ωSpace → ℂ) (U W : Set ωSpace),
      IsMeromorphicInCoordinatesOn C U → 0 ∈ U → W.Nonempty →
      (∀ (m : ℕ) (coord : (Fin m → ℂ) ≃ₗ[ℂ] ωSpace), IsOpen (coord ⁻¹' W)) →
      (∀ ω ∈ W, (∀ R : P.powerset, Integrable (normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω)
        ((dk).prod μR[P,R])) ∧
        C ω = ∑ R : P.powerset, ∫ z, normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω z ∂((dk).prod μR[P,R])) →
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' φ ψ 0
        ((a : ℂ) * ((∫ y, β y) : ℂ) * C 0) := by
  have hJ : (P : Set Roots) = Q[P].val := (finsetIndex_val_eq hG hi hν hP).symm
  let : SFinite μM := inferInstance
  obtain ⟨a, ha, hW⟩ := weightedTermComparison hG hi hν D hK hρ hP (P : Set Roots) hJ μM e β hβi hβm
  refine ⟨a, ha, ?_⟩
  intro Tp φ ψ hφc hφ hψc hψ x x' hxx' j l hφx hψx C U W hCU hU hWne hWo hval
  let a' : ℂ := (a : ℂ) * ((∫ y, β y) : ℂ)
  refine ⟨fun ω => a' * C ω, U, W, ?_, hU, rfl, hWo, hWne, ?_⟩
  · simpa only [mul_comm a'] using hCU.mul_const' hCU.isOpenDenseInCoordinates a'
  · intro ω hω
    obtain ⟨hint, hvalω⟩ := hval ω hω
    have hw (R : P.powerset) := hW R Tp ω hφc hφ hψc hψ x x' hxx' hφx hψx (hint R)
    have he (R : P.powerset) (g : K)
        (m : AdelicGroupPoints F (Standard.leviScheme i ν (P : Set Roots))) :
        (β (parameterCoordinates F _ e (characterLog F _ (l m))) : ℂ) *
            parameterPower F _ (-(x + parameterConj F _ x')) (l m) *
            leviPairingKernel hG hi D hK hρ R.val P Tp ω φ ψ (j m) g.val =
          leviTwistedPairingIntegrand hG hi D hK hρ R.val P Tp e β x x' ω φ ψ g m := by
      simp only [leviTwistedPairingIntegrand, leviPairingKernel, j, l, map_comp_apply_of_hom]
      ring
    have hiW (R : P.powerset) : Integrable
        (fun z : K × LeftCosetSpace (leviParabolicRationalSubgroup i ν (R.val : Set Roots) (P : Set Roots)) =>
          leviTwistedPairingIntegrand hG hi D hK hρ R.val P Tp e β x x' ω φ ψ z.1 z.2.out)
        ((dk).prod (leviParabolicQuotientMeasure i ν (R.val : Set Roots) (P : Set Roots) μM)) := by
      exact (hw R).1.congr (ae_of_all _ fun z => he R z.1 z.2.out)
    refine ⟨fun R hR => hiW ⟨R, hR⟩, ?_⟩
    beta_reduce
    rw [hvalω, Finset.mul_sum]
    unfold leviTwistedTruncatedInnerProduct
    rw [← Finset.sum_coe_sort P.powerset]
    refine Finset.sum_congr rfl fun R _ => ?_
    have : SFinite (leviParabolicQuotientMeasure i ν (R.val : Set Roots) (P : Set Roots) μM) := by
      unfold leviParabolicQuotientMeasure LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
      infer_instance
    rw [← integral_prod _ (hiW R)]
    simp only [j, l] at he
    simpa only [he, a'] using (hw R).2.symm

end Langlands.Global.ArthurTruncation
