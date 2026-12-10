import Langlands.Global.AdelicParabolicCompactCover
import Langlands.Global.AdelesLocallyCompactProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.SimilitudeRationalSlice
import Langlands.Shimura.PEL.HarrisKottwitzProductHaar
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide
import Langlands.Shimura.Unitary.KottwitzCayleyBoxVolume
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Reference centralizer measures for the regular Harris count -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace
  finiteAdelicBorelSpace localPointsMeasurableSpace localPointsBorelSpace
  primeToPointsMeasurableSpace primeToPointsBorelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H :=
  Subtype.borelSpace _

private theorem exists_countingQuotientMeasure {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Λ : Subgroup G) [DiscreteTopology Λ]
    [MeasurableSpace Λ] [BorelSpace Λ] [CompactSpace (LeftQuotient Λ)]
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ ν : Measure (LeftQuotient Λ), IsCompatible Λ μ Measure.count ν ∧ ν Set.univ < ∞ := by
  have hΛ : IsClosed (Λ : Set G) := Subgroup.isClosed_of_discreteTopology
  let : PolishSpace G := polishSpace_of_locallyCompact_group G
  let : (Measure.haar : Measure G).IsMulRightInvariant :=
    compactDiscreteQuotientHaarRightInvariant G Λ
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance) inferInstance
  let : μ.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μ (Measure.haar : Measure G)]
    infer_instance
  let : (Measure.count : Measure Λ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨ν, hν⟩ := compatibleMeasureExists Λ hΛ μ Measure.count
  let : (ν : Measure (LeftQuotient Λ)).Regular := hν.regular
  exact ⟨ν, hν, isCompact_univ.measure_lt_top⟩

/-- Projection along a compact real slice gives the counting-normalized finite
centralizer quotient of finite mass. -/
theorem nonempty_finiteCentralizerQuotient_of_compactSlice {B : Type}
    [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] (τ : AlgebraInvolution ℚ B)
    [CompactSpace τ.realSlice] [CompactSpace (LeftQuotient τ.rationalSliceSubgroup)]
    (μ : Measure τ.FiniteAdelicPoints) [μ.IsHaarMeasure] :
    Nonempty (FiniteCentralizerQuotient τ μ) := by
  let Λ := τ.rationalSliceSubgroup
  let Δ := τ.finiteAdelicDiagonal.range
  let F := τ.FiniteAdelicPoints
  let π := MonoidHom.snd τ.realSlice F
  let v : Langlands.Global.FinitePlace ℚ :=
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial (FiniteAdeles ℚ) := (finiteEvaluation v).toRingHom.domain_nontrivial
  let : DiscreteTopology Λ :=
    SetLike.isDiscrete_iff_discreteTopology.mp τ.isDiscrete_rationalSliceSubgroup
  have hinj : Function.Injective (fun x : Λ => x.val.2) := by
    rintro ⟨x, ⟨a, rfl⟩⟩ ⟨y, ⟨b, rfl⟩⟩ h
    exact Subtype.ext (congrArg τ.rationalSlicePoint (τ.diagonalPoints_injective _ h))
  have hval : IsClosedEmbedding (Subtype.val : Λ → τ.SlicePoints) :=
    .subtypeVal (p := fun x : τ.SlicePoints => x ∈ Λ) τ.isClosed_rationalSliceSubgroup
  have hπ : IsClosedEmbedding (fun x : Λ => x.val.2) :=
    .of_continuous_injective_isClosedMap (continuous_snd.comp continuous_subtype_val)
      hinj (isClosedMap_snd_of_compactSpace.comp hval.isClosedMap)
  have hrange : Set.range (fun x : Λ => x.val.2) = (Δ : Set F) := by
    ext x
    exact ⟨fun ⟨⟨_, ⟨a, rfl⟩⟩, ha⟩ => ⟨a, ha⟩,
      fun ⟨a, ha⟩ => ⟨⟨τ.rationalSlicePoint a, ⟨a, rfl⟩⟩, ha⟩⟩
  have hmap : Λ.map π ≤ Δ := by
    rintro _ ⟨z, hz, rfl⟩
    change π z ∈ (Δ : Set F)
    rw [← hrange]
    exact ⟨⟨z, hz⟩, rfl⟩
  let : CompactSpace (LeftQuotient Δ) :=
    @compactSpace_leftQuotient_of_surjective τ.SlicePoints _ _ F _ _
      π continuous_snd (fun x => ⟨(1, x), rfl⟩) Λ Δ hmap
      (inferInstance : CompactSpace (LeftQuotient τ.rationalSliceSubgroup))
  let : DiscreteTopology Δ := SetLike.isDiscrete_iff_discreteTopology.mp
    (hrange ▸ hπ.isEmbedding.isInducing.isDiscrete_range)
  let : T2Space (FiniteAdeles ℚ) := t2Space_finiteAdeles ℚ
  let : LocallyCompactSpace (FiniteAdeles ℚ) := finiteAdeles_locallyCompactSpace ℚ
  let : T2Space F := τ.points_t2Space (FiniteAdeles ℚ)
  let : LocallyCompactSpace F := τ.points_locallyCompactSpace (FiniteAdeles ℚ)
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology F := points_secondCountableTopology τ (FiniteAdeles ℚ)
  obtain ⟨ν, hν, hνF⟩ := exists_countingQuotientMeasure Δ μ
  exact ⟨⟨ν, hν, hνF⟩⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀))

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "H" => QuotientPoints σ

include C in
omit [IsScalarTower ℚ K A] in
/-- The rational quotient of a Harris centralizer slice is compact in the
division case. -/
theorem compactSpace_centralizerRationalSliceQuotient (hdiv : D.IsDivision)
    (γ : (σ).similitudes) : CompactSpace (LeftQuotient (τ γ).rationalSliceSubgroup) := by
  let : IsSimpleRing A := D.simple
  let : LocallyCompactSpace H := quotientPoints_locallyCompactSpace D C
  let : PolishSpace H := quotientPoints_polishSpace D C
  let : DiscreteTopology (rationalSubgroup σ) :=
    SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_rationalSubgroup D C)
  let : CompactSpace (LeftQuotient (rationalSubgroup σ)) :=
    compactSpace_rationalQuotient D C hdiv
  let r : rationalSubgroup σ := ⟨rationalPoint σ γ, ⟨γ, rfl⟩⟩
  let : CompactSpace (LeftQuotient (rationalCentralizer σ γ)) :=
    compactSpace_rationalCentralizer_of_compact (rationalSubgroup σ) r
  let e := centralizerSliceProductEquiv σ γ
  exact (LeftCosetSpace.congrHomeomorph (τ γ).rationalSliceSubgroup
    (rationalCentralizer σ γ) e (centralizerSliceProductEquiv_map_rational σ γ)).symm.compactSpace

include C in
/-- The representative of each regular stable class admits a real slice Haar,
two finite Haar factors, and compatible counting quotient measures. -/
theorem exists_regularStableCentralizerMeasures (hdiv : D.IsDivision) (p : ℕ) [Fact p.Prime]
    (a : RegularRationalStableClass D)
    (hcompact : Langlands.Shimura.PEL.KottwitzPointCount.IsElliptic D a.representative.val →
      CompactSpace (τ a.representative.val).realSlice) :
    ∃ M : RegularStableCentralizerMeasures D a p, M.reference = a.representative.val ∧
      M.finite.atP.IsHaarMeasure ∧ M.finite.away.IsHaarMeasure := by
  let γ := a.representative.val
  let s := τ γ
  let : IsSimpleRing A := D.simple
  let : CompactSpace (LeftQuotient s.rationalSliceSubgroup) :=
    compactSpace_centralizerRationalSliceQuotient D C hdiv γ
  let : T2Space s.realSlice := t2Space_normOne _
  let : LocallyCompactSpace s.realSlice := locallyCompactSpace_normOne _
  let : SecondCountableTopology s.realSlice := secondCountableTopology_normOne _
  let : T2Space (FiniteAdeles ℚ) := t2Space_finiteAdeles ℚ
  let : LocallyCompactSpace (FiniteAdeles ℚ) := finiteAdeles_locallyCompactSpace ℚ
  let : T2Space s.FiniteAdelicPoints := s.points_t2Space (FiniteAdeles ℚ)
  let : LocallyCompactSpace s.FiniteAdelicPoints := s.points_locallyCompactSpace (FiniteAdeles ℚ)
  let : T2Space s.SlicePoints := s.slicePoints_t2Space
  let : LocallyCompactSpace s.SlicePoints :=
    inferInstanceAs (LocallyCompactSpace (s.realSlice × s.FiniteAdelicPoints))
  let : LocallyCompactSpace (BaseField p) := baseField_locallyCompactSpace p
  let : T2Space (s.Points (BaseField p)) := s.points_t2Space (BaseField p)
  let : LocallyCompactSpace (s.Points (BaseField p)) := s.points_locallyCompactSpace (BaseField p)
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology s.FiniteAdelicPoints :=
    points_secondCountableTopology s (FiniteAdeles ℚ)
  let : SecondCountableTopology s.SlicePoints :=
    inferInstanceAs (SecondCountableTopology (s.realSlice × s.FiniteAdelicPoints))
  let e := (localSplit p s).symm.toHomeomorph
  let : SecondCountableTopology (s.Points (BaseField p)) :=
    (e.isEmbedding.comp (isEmbedding_prodMkLeft (1 : s.PrimeToPoints p))).secondCountableTopology
  let : SecondCountableTopology (s.PrimeToPoints p) :=
    (e.isEmbedding.comp (isEmbedding_prodMkRight (1 : s.Points (BaseField p)))).secondCountableTopology
  let : T2Space (PrimeToFiniteAdeles p) := t2Space_primeToFiniteAdeles p
  let : LocallyCompactSpace (PrimeToFiniteAdeles p) := locallyCompactSpace_primeToFiniteAdeles p
  let : T2Space (s.PrimeToPoints p) := s.points_t2Space (PrimeToFiniteAdeles p)
  let : LocallyCompactSpace (s.PrimeToPoints p) := s.points_locallyCompactSpace (PrimeToFiniteAdeles p)
  let μR : Measure s.realSlice := Measure.haar
  let μp : Measure (s.Points (BaseField p)) := Measure.haar
  let μaway : Measure (s.PrimeToPoints p) := Measure.haar
  let μF : FiniteCentralizerHaar s p :=
    ⟨μp, μaway, (localSplit p s).symm.isHaarMeasure_map (μp.prod μaway)⟩
  let : μF.product.IsHaarMeasure := μF.haar
  let μ := sliceProductMeasure s μR μF.product
  let : μ.IsHaarMeasure := (isSliceProductHaar_sliceProductMeasure s μR μF.product).haar
  let : DiscreteTopology s.rationalSliceSubgroup :=
    SetLike.isDiscrete_iff_discreteTopology.mp s.isDiscrete_rationalSliceSubgroup
  obtain ⟨ν, hν, _⟩ := exists_countingQuotientMeasure s.rationalSliceSubgroup μ
  let M : RegularStableCentralizerMeasures D a p :=
    { reference := γ
      sameClass := IsConj.refl _
      real := μR
      finite := μF
      rational := ν
      rationalCompatible := hν
      finiteQuotient := fun h => by
        let : CompactSpace s.realSlice := hcompact h
        exact Classical.choice (nonempty_finiteCentralizerQuotient_of_compactSlice s μF.product) }
  exact ⟨M, rfl, inferInstanceAs μp.IsHaarMeasure, inferInstanceAs μaway.IsHaarMeasure⟩

end Langlands.Shimura.KottwitzGlobal
