import Langlands.Covering.KazhdanPatterson.KPSelectedGridContinuation
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceStarIntegralNormalization
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFinitePlaceSlices
import Langlands.Covering.KazhdanPatterson.KPSectionAverageFlatIntertwining
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatInversionComparison

/-! # Selected continuation of star averages from archimedean grid kernels -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory IsDedekindDomain KTheory
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicCoordinateExhaustion Langlands.Global.HeckeEulerProduct
open Langlands.Global.RankinSelbergGlobal.RectangleTate Langlands.LocalFactor.Archimedean
open HeckeFunctionalEquation GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact

universe u v

variable {K : Type u} [Field K] [NumberField K]

set_option quotPrecheck false

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" q:max => (HeightOneSpectrum.adicAbv K q).Completion
local notation "R" => {q : NumberField.InfinitePlace K // q.IsReal}
local notation "C" => {q : NumberField.InfinitePlace K // q.IsComplex}
local notation "P(" S ")" => kpSelectedCoverPlaces S
local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance (q : FinitePlace K) : MeasurableSpace (F q) := borel _

section ArchimedeanKernel

variable {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1) (S : Finset (FinitePlace K))

/-- Continuation of a single joint archimedean kernel of the selected grid. -/
def HasKPSelectedArchimedeanGridContinuation (l : Fin r → ℝ)
    (χ : Fin r → Fin r → HeckeCharacter K) (w : Equiv.Perm (Fin r))
    (f : D.cocycle.Extension → ℂ) (a x : D.RestrictedLocalCovers)
    (z : ∀ q : S, (D.localCocycle (.inl q.val)).Extension) : Prop :=
  let I := permutationInversions r w
  ∀ (dR : I → R → RealCharacterData) (dC : I → C → ComplexCharacterData),
    (∀ i q, IsRealCharacterPresentation q.2
      ((χ i.val.1 i.val.2).infiniteComponent q.1) (dR i q)) →
    (∀ i q, IsComplexCharacterPresentation q.2
      ((χ i.val.1 i.val.2).infiniteComponent q.1) (dC i q)) →
    ∃ (B : ℝ) (H : (Fin r → ℂ) → ℂ),
      DifferentiableOn ℂ H {ν | ∀ i j : Fin r, i < j →
        (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1} ∧
      ∀ ν ∈ kpEisensteinConvergenceSet l,
        (∀ i : I, B < ((n : ℂ) * (ν i.val.1 - ν i.val.2)).re) →
        let g := kpSelectedArchimedeanGridKernel D hA S f ν w a x z
        let μ := kpSelectedArchimedeanGridMeasure (K := K) w
        Integrable g μ ∧ H ν = kpSelectedArchimedeanDenominator (n := n) w dR dC ν * ∫ b, g b ∂μ

end ArchimedeanKernel

private def finiteIntegersPositiveCompacts (q : FinitePlace K) :
    TopologicalSpace.PositiveCompacts (FiniteCompletion K q) where
  carrier := q.adicCompletionIntegers K
  isCompact' := isCompact_adicCompletionIntegers K q
  interior_nonempty' := by
    have hopen : IsOpen (q.adicCompletionIntegers K : Set (FiniteCompletion K q)) :=
      Valued.isOpen_valuationSubring _
    rw [hopen.interior_eq]
    exact ⟨0, zero_mem _⟩

namespace WeilHilbertSymbol

variable {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K, (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
    Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1)) (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)

set_option hygiene false

local notation "r" => (m + 1)
local notation "D₀" =>
  @kpNumberFieldAdelicCocycleData K _ _ n _ hζ r c hc ρ J hJ s hs
local notation "hA" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "G" => (D₀).cocycle.Extension
local notation "E" q:max => ((D₀).localCocycle q).Extension
local notation "I(" w ")" => permutationInversions r w

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ)

private local instance : TopologicalSpace G := (D₀).adelicTopology

local notation "P₀" => kpPowerCenterPreimage D₀ c
local notation "S₀" => kpRationalPowerCenterSubgroup D₀ c σ
local notation "Γ" => kpEisensteinSections D₀ c σ hOpen hπ hA hσ

set_option maxHeartbeats 1000000 in
/-- The finite grid of a star average supplies the entire finite-place
continuations. Joint archimedean continuation then suffices for the selected
adelic integral. -/
def KPStarSelectedGridContinuationStatement : Prop :=
  ∀ (μA : AdeleMeasure), IsCovolumeOneAdeleHaar μA → Injective ε →
  ∀ (ω : P₀ →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
  ∀ (χ : Fin r → Fin r → HeckeCharacter K),
    (∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
  ∀ (L : ∀ q, Subgroup (E q)), IsKPLocalMaximalAbelianFamily D₀ L →
    let Ls := kpAdelicLocalProduct D₀ L
    let Q := kpStarQuotient D₀ c σ L
    letI : MeasurableSpace Q := borel _
    CompactSpace Q →
  ∀ (hcL : P₀ ≤ Ls) (hT : Ls ≤ kpAdelicTorusPreimage D₀) (χStar : Ls →* ℂˣ),
    IsKPStarCharacter D₀ c σ Ls hcL ω χStar →
  ∀ (μ : Measure Q), IsFiniteMeasure μ → SMulInvariantMeasure Ls Q μ →
  ∀ (w : Equiv.Perm (Fin r)) (f : G → ℂ), f ∈ Γ ω →
  ∀ (a x : (D₀).RestrictedLocalCovers),
    (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
    let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)
    let ψ := kpSectionAverage p Ls S₀ hB χStar μ f
  ∀ (S : Finset (FinitePlace K)) (φ : (∀ q : P(S), E q.val) → ℂ) (Φ : ∀ q, E q → ℂ),
    (∀ q ∉ P(S), Φ q 1 = 1) →
    (∀ z : (D₀).RestrictedLocalCovers,
      ψ ((D₀).coverMap z) = φ (fun q => z q.val) *
        ∏ᶠ q : {q // q ∉ P(S)}, Φ q.val (z q.val)) →
    (∀ z, HasKPSelectedArchimedeanGridContinuation D₀ hA S l χ w ψ a x z) →
    HasKPSelectedSphericalContinuation n l w χ S (fun ν =>
      ∫ y in integralOutside I(w⁻¹) S,
        kpIntertwiningSelectedFactor D₀ hA P(S) ψ ν w a x y
        ∂(Measure.pi fun _ : I(w⁻¹) => μA))

include hcoeff in
set_option maxHeartbeats 2000000 in
theorem kpStarSelectedGridContinuation :
    KPStarSelectedGridContinuationStatement hζ c hc ρ hJ s hs hOpen hπ σ hσ ε := by
  intro μA hμA hε ω l hω hl χ hχ L hL Ls Q hQ hcL hT χStar hχStar μ hμ hμinv
    w f hf a x ha hB ψ S φ Φ hΦ hφ hArch
  let : MeasurableSpace Q := borel _
  let : BorelSpace Q := ⟨rfl⟩
  let : CompactSpace Q := hQ
  let : IsFiniteMeasure μ := hμ
  let : IsLocallyFiniteMeasure μ := IsFiniteMeasure.toIsLocallyFiniteMeasure μ
  let : IsTopologicalGroup G := (D₀).adelic_isTopologicalGroup hOpen
  let : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := by
    have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin r)).smooth
    infer_instance
  let hCov := isFiniteCentralCovering_kpCoverProjection D₀ hOpen hπ
  let : SecondCountableTopology G := hCov.secondCountableTopology
  let : LocallyCompactSpace G := hCov.locallyCompactSpace
  have hψ : Continuous ψ := by
    have hcomm := kpAdelicLocalProduct_mul_comm D₀ L hL.2.1
    have hleft := kpEisensteinSections_mul_of_mem_star D₀ c σ hσ hOpen hπ hA
      ω Ls hcL hB χStar hχStar hf
    have hproj := (kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ).continuous
    have hfactor := continuous_kpSectionFactor p Ls hB hχStar.1
      (continuous_borelHalfModulus_of_le_borelTorusPreimage hproj hT hB)
    have hcont := continuous_kpSectionAverageIntegrand_prod hcomm hleft hf.1.1 hfactor
    change @Continuous G ℂ (D₀).adelicTopology _
      (fun x => ∫ q : Q, kpSectionAverageIntegrand p Ls S₀ hB χStar f x q ∂μ)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ)
        (hcont.comp continuous_swap) isCompact_univ
  let T := S.map (Function.Embedding.inl : FinitePlace K ↪ V)
  have hTP : T ⊆ P(S) := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.inl_mem_disjSum.mpr hv
  have hTF (q : V) (hq : q ∈ T) : ∃ v : FinitePlace K, q = .inl v := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨v, rfl⟩
  obtain ⟨t, η, hη, hInterp⟩ := kpSectionAverageFinitePlaceTensor D₀ hOpen hπ c hA σ hσ
    L hT χStar μ inferInstance hQ hμ hμinv hL hcL ω hχStar f hf P(S) T hTP hTF φ Φ hΦ hφ
  obtain ⟨z, e, he, hGrid⟩ := kpSelectedFiniteGridReindex D₀ S φ hTP t η hη hInterp
  let μF (q : S) : Measure (FiniteCompletion K q.val) :=
    Measure.addHaarMeasure (finiteIntegersPositiveCompacts q.val)
  let (q : S) : (μF q).IsAddHaarMeasure :=
    inferInstanceAs (Measure.addHaarMeasure (finiteIntegersPositiveCompacts q.val)).IsAddHaarMeasure
  refine kpSelectedGridContinuation D₀ hA hOpen hπ σ hσ S μA hμA μF
    (fun q => Measure.addHaarMeasure_self) l χ w ψ hψ a x z e
    (fun ν => kpSelectedIntertwiningFiniteGrid D₀ hA S ψ φ Φ hΦ hφ z e hGrid ν w a x) ?_ ?_
  · intro t ht q
    have hlocal := kpSectionAverageFinitePlaceSlices D₀ hOpen hπ c hA σ hσ L hT χStar μ
      hμinv hL hcL ω hχStar f hf P(S) φ Φ hΦ hφ q.val (kpSelectedFiniteIndex S q).property _ (he q (t q))
    have hap : projection ((D₀).localCocycle (.inl q.val)) (a (.inl q.val)) =
        (permutation r (F q.val) w)⁻¹ := by
      change (a (.inl q.val)).right = _
      rw [← kpAdelicGLEval_projection_coverMap D₀ a (.inl q.val), ha, map_inv, hσ, map_inv,
        kpAdelicGLEval_rational_permGL]
      rfl
    let μq := kpSelectedFiniteLocalMeasure q.val (μF q)
    obtain ⟨Hcont, hHcont, hval⟩ := kpFinitePlaceStarIntegralNormalization hζ c hc ρ hcoeff hJ s hs
      q.val hOpen hπ σ ε hB hε hL ω l hω hl hcL χStar hχStar χ hχ μq
      (kpSelectedFiniteLocalMeasure_isAddHaarMeasure q.val (μF q)) w a x hap _ hlocal
    refine ⟨Hcont, hHcont, fun ν hν => ?_⟩
    have hchamber (ij : Fin r × Fin r) (hij : ij ∈ I(w)) :
        l ij.2 + (ν ij.2).re < l ij.1 + (ν ij.1).re := by
      have h := IsKPEisensteinDominant.one_lt_sub hν ((mem_permutationInversions_iff r w ij).mp hij).1
      linarith
    refine ⟨(hval ν hchamber).1, ?_⟩
    rw [kpSelectedFiniteDenominator, Finset.prod_coe_sort (I(w))
      (fun ij => 1 - coeff (χ ij.1 ij.2) q.val ((n : ℂ) * (ν ij.1 - ν ij.2)))]
    exact (hval ν hchamber).2
  · intro dR dC hdR hdC
    choose B A hAhol hAval using fun t : z => hArch t.val dR dC hdR hdC
    obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
    exact ⟨b, fun t ht => ⟨A ⟨t, ht⟩, hAhol ⟨t, ht⟩, fun ν hν hbound =>
      hAval ⟨t, ht⟩ ν hν (fun i => (hb (Set.mem_range_self ⟨t, ht⟩)).trans_lt (hbound i))⟩⟩

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
