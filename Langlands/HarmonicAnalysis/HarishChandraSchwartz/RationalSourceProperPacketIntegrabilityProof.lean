import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviOriginalOrbitXiBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardConstantTermEstimate
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiChangeMinimal
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TemperedPairing

/-! # Waldspurger VI.2.2: product integrability of Schwartz tests against wave packets

This file proves `RationalSourceProperPacketIntegrabilityStatement`. On a semistandard
component the coefficients of a smooth orbit section are bounded by a constant times `Ξ`,
uniformly on the orbit (Lemma VI.2.2); the density is continuous on the compact orbit; and
a Schwartz function times `Ξ` is integrable by Lemma II.1.5. Neither the cuspidality of the
test nor the properness of the component is used. -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz

section Generic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X]
  {O : Type*} [TopologicalSpace O] [CompactSpace O] [MeasurableSpace O] [OpensMeasurableSpace O]

/-- A continuous function `φ` with `φ Ξ` integrable, a continuous density `D` on a compact
space and a separately continuous kernel `E` bounded by `c Ξ` give an integrable product
on `X × O` for a finite measure on `O`. -/
theorem integrable_prod_mul_of_le_weight (m0 : Measure X) [SFinite m0] (m1 : Measure O)
    [IsFiniteMeasure m1] {φ : X → ℂ} (hφ : Continuous φ) {Ξ : X → ℝ} (hΞ : ∀ x, 0 ≤ Ξ x)
    (hφΞ : Integrable (fun x => φ x * (Ξ x : ℂ)) m0) {D : O → ℂ} (hD : Continuous D)
    {E : O → X → ℂ} (hEX : ∀ ω, Continuous (E ω)) (hEO : ∀ x, Continuous fun ω => E ω x)
    {c : ℝ} (hE : ∀ ω x, ‖E ω x‖ ≤ c * Ξ x) :
    Integrable (fun y : X × O => φ y.1 * (D y.2 * E y.2 y.1)) (m0.prod m1) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ ω, ‖D ω‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_univ.image hD.norm).bddAbove
    exact ⟨B, fun ω => hB ⟨ω, Set.mem_univ _, rfl⟩⟩
  have hmeas : StronglyMeasurable
      (Function.uncurry fun (x : X) (ω : O) => φ x * (D ω * E ω x)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω => hφ.mul (continuous_const.mul (hEX ω)))
      (fun x => (continuous_const.mul (hD.mul (hEO x))).stronglyMeasurable)
  refine Integrable.mono' ((hφΞ.norm.const_mul (B * c)).comp_fst m1)
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y.2)
  have hΞn : ‖((Ξ y.1 : ℝ) : ℂ)‖ = Ξ y.1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hΞ y.1)]
  change ‖φ y.1 * (D y.2 * E y.2 y.1)‖ ≤ B * c * ‖φ y.1 * ((Ξ y.1 : ℝ) : ℂ)‖
  rw [norm_mul, norm_mul, norm_mul, hΞn]
  have h1 : ‖D y.2‖ * ‖E y.2 y.1‖ ≤ B * (c * Ξ y.1) :=
    mul_le_mul (hB y.2) (hE y.2 y.1) (norm_nonneg _) hB0
  calc ‖φ y.1‖ * (‖D y.2‖ * ‖E y.2 y.1‖) ≤ ‖φ y.1‖ * (B * (c * Ξ y.1)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = B * c * (‖φ y.1‖ * Ξ y.1) := by ring

end Generic

namespace RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

local instance sourceBoundParabolicLC (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) := (isClosed_parabolic p).locallyCompactSpace

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma VI.2.2 on an actual semistandard component: the coefficients of a smooth orbit
section are bounded on the whole orbit by one constant times the ambient `Ξ` of a compact
`K` with `G(F) = P₀(F) K`, when the compact picture uses `K`. -/
theorem exists_norm_sourceCoefficient_le_rationalXi
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    {p : SemistandardSpectralIndex i} (model : LeviModel p) (r : CocharacterPresentation hG p)
    (d : CompactData p) (hd : d.compact = K)
    (pi : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
    (C : Subgroup (levi p)) [C.Normal] (hC : C ≤ Subgroup.center (levi p))
    [MeasurableSpace (levi p ⧸ C)] [BorelSpace (levi p ⧸ C)]
    (mu : Measure (levi p ⧸ C)) [mu.IsHaarMeasure]
    (hsq : IsSquareIntegrableModCentralSubgroup C hC pi.obj.representation mu)
    (v : smoothOrbitSections model d pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ω : discreteSeriesOrbit C hC mu model.normCharacters
        (discreteSeriesClass C hC mu pi hsq)) (g : rationalPoints G),
      ‖SourcePacket.coefficientMap hG model r d pi C hC mu hsq v ω g‖ ≤
        c * rationalXi hK hPK g := by
  classical
  subst hd
  obtain ⟨ξ, hξ, J, hJ, hp⟩ := exists_standard_presentation hG hi p
  let : Fintype (RationalPointFamily.SimpleRoot i ξ) :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ξ).fintype
  let I : Finset (RationalPointFamily.SimpleRoot i ξ) :=
    Finset.univ.filter (fun α => (α : characterLattice S) ∈ J)
  have hI : RationalPointFamily.rootSet i ξ I = J := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact (Finset.mem_filter.mp hβ).2
    · intro hα
      exact ⟨⟨α, hJ hα⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, rfl⟩
  have hJI := RationalPointFamily.rootSet_subset i ξ I
  have hp' : p = SemistandardSpectralIndex.ofStandard hG hi ξ hξ _ hJI :=
    hp.trans (SemistandardSpectralIndex.ext
      (congrArg (standardParabolic i ξ) hI.symm)
      (congrArg (standardLevi i ξ) hI.symm)
      (congrArg (standardUnipotent i ξ) hI.symm))
  clear hp
  subst p
  have hKξ := IsIwasawaPair.rationalChangeMinimal hG hi hν hξ hPK
  obtain ⟨K0, hK0, _, _, hbasis, _, hLeviCover⟩ := hasSpecialPacketCompact hi ξ hG hξ
  let : CompactSpace (d.compact : Subgroup (rationalPoints G)) :=
    isCompact_iff_compactSpace.mp hK
  let KM : Subgroup (levi (SemistandardSpectralIndex.ofStandard hG hi ξ hξ _ hJI)) :=
    rationalProjectedLeviCompact hG hi hξ I (K := d.compact)
  have : CompactSpace KM :=
    isCompact_iff_compactSpace.mp (isCompact_rationalProjectedLeviCompact hG hi hξ I hK)
  obtain ⟨c, hc, hb⟩ := exists_norm_unitaryOrbitCoefficientMap_le_xi_arbitraryCompact
    (G := rationalPoints G) (decomposition _) (isClosed_radical _) (isClosed_parabolic _)
    d.compact hK d.factorization (ambient_modularCharacter hG)
    (parabolic_modularCharacter hG model r d) model.normCharacters pi
    model.continuous_normCharacters d.projection_continuous model.unitaryCoordinates.toMulEquiv
    C hC mu hsq (radical_isUnimodular hG r)
    (rationalLeviData hG hi hξ hJI d.compact.isOpen hK) hKξ
    KM
    (isIwasawaPair_rationalProjectedLeviCompact hG hi hξ I hKξ)
    (isOpen_rationalProjectedLeviCompact hG hi hξ I)
    (standardLeviMinimalModulusOf_eq_one_sourceCompact hG hi hξ hJI
      (isOpen_rationalProjectedLeviCompact hG hi hξ I)
      (isCompact_rationalProjectedLeviCompact hG hi hξ I hK))
    (fun q hq => rationalMinimalModulus_eq_one i ξ d.compact.isOpen hK q hq)
    (hasXiBoundedCoefficients_standardLeviProjectedCompact hG hi hξ I hK hKξ hK0
      hbasis (hLeviCover _ hJI) pi C hC mu hsq) v
  refine ⟨c, hc, fun ω g => ?_⟩
  have hx : xi (G := rationalPoints G) hKξ (rationalMinimalModulus i ξ) g =
      rationalXi hK hKξ g := rfl
  rw [← rationalXi_changeMinimal hG hi hν hξ d.compact.isOpen hK hPK hKξ g, ← hx]
  exact hb ω g

end RationalSemistandard

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Waldspurger, Lemme VI.2.2**, consequence used in VII.2 and VIII.2.3: at the source
compact and Haar measure, the product of a translated Schwartz test with the
density-weighted coefficient of a smooth orbit section is integrable on the product of the
group and the orbit. -/
theorem rationalSourceProperPacketIntegrability :
    RationalSourceProperPacketIntegrabilityStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν K hK hPK _ N _ ρ hρ T _ a ha _ _ _ _ mu _ _ d hd _
    hindex rs Q _ f _ t _ v g
  have : Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
    ⟨Langlands.BruhatTits.rationalPointCompactOpenSubgroup F G⟩
  obtain ⟨L, hLc, -, -, hbasis, hcover, -⟩ := hasSpecialPacketCompact hi ν hG hν
  have hsw := rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F G hG S i hi ν hν
    (L : Subgroup (rationalPoints G)) L.isOpen hLc hbasis hcover
    (K : Subgroup (rationalPoints G)) K.isOpen hK hPK N ρ hρ
    (RationalDynamicSource.ambientHaar K hK)
  have hw := rationalL2Weights K.isOpen hK hPK ρ hsw
  have hΞc : Continuous fun h => ((rationalXi hK hPK h : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_rationalXi K.isOpen hK hPK)
  have hgrowth : HasTemperedGrowth (rationalXi hK hPK) (rationalHeight (F := F) ρ)
      fun h => ((rationalXi hK hPK h : ℝ) : ℂ) := by
    refine ⟨1, 0, fun h => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (rationalXi_pos K.isOpen hK hPK h).le,
      Real.rpow_zero, one_mul, mul_one]
  obtain ⟨s, hs⟩ := (hasTemperedGrowth_iff (rationalXi_pos K.isOpen hK hPK)
    (rationalHeight_nonneg ρ) _).mp hgrowth
  have hint (u : RationalSchwartzSpace hK hPK ρ) :
      Integrable (fun h => conj (u h) * ((rationalXi hK hPK h : ℝ) : ℂ))
        (RationalDynamicSource.ambientHaar K hK) := by
    have := Space.integrable_mul hw hΞc (r := -s) (by rwa [neg_neg]) (Space.complexConj u)
    simpa only [Space.complexConj_apply] using this
  have hcont (u : RationalSchwartzSpace hK hPK ρ) : Continuous fun h => conj (u h) :=
    Complex.continuous_conj.comp (Space.continuous u)
  obtain ⟨c, -, hc⟩ := exists_norm_sourceCoefficient_le_rationalXi hG hi hν hK hPK
    (chosenLeviModel t.1) (rs t.1) (d t.1) (hd t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    v
  have := SourcePacket.sourceOrbit_compactSpace (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
  have hD : Continuous (GlobalForm.componentDensity hG a ha mu rs Q t) :=
    SourceForm.continuous_orbitDensity hG (chosenLeviModel t.1) (rs t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
      ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
        (mu t.1) t.2) (Q t)
  have hEO (h : rationalPoints G) :=
    SourcePacket.continuous_coefficient hG (chosenLeviModel t.1) (rs t.1) (d t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
      ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
        (mu t.1) t.2) v h
  have hΞ (h : rationalPoints G) : 0 ≤ rationalXi hK hPK h := (rationalXi_pos K.isOpen hK hPK h).le
  have hprod (u : RationalSchwartzSpace hK hPK ρ) :=
    integrable_prod_mul_of_le_weight (RationalDynamicSource.ambientHaar K hK)
      (SourceMeasure.normalizedOrbitMeasure (chosenLeviModel t.1) (a t.1) (ha t.1) (hindex t.1)
        (mu t.1) (discreteSeriesClass ((chosenLeviModel t.1).splitCenter (a t.1))
          ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
          (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
          (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
            (mu t.1) t.2)))
      (hcont u) hΞ (hint u) hD (fun ω => LocallyConstant.continuous _) hEO hc
  exact ⟨hprod (GlobalSynthesis.properPacketRightTest hG hi hν hK hPK ρ f g),
    hprod (GlobalSynthesis.properPacketLeftTest hG hi hν hK hPK ρ f g)⟩

end Langlands.HarishChandraSchwartz
