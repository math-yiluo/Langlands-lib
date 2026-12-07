import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDynamicInductionEquiv
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularConull
import Langlands.Representation.Plancherel.DynamicDenseRegularUnitaryTwists
import Langlands.Representation.Plancherel.ParabolicConullRegularUnitaryTwists

/-! # Normalizer regularity on semistandard discrete-series orbits -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.Plancherel.DynamicRegularUnitaryInduction

open Aubert.General.RepresentedParabolic
open DynamicOppositeStandardIntertwining ActualCommonLeviTensor ActualCommonLeviV3
open DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentations UnramifiedOperatorFamily

open private hasCentralCharacter_representationOfEq nontrivial_representationOfEq
  from Langlands.Representation.Plancherel.DynamicDenseRegularUnitaryTwists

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
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
  (ha : IsSplitComponent a) (A : SmoothRep.{0, u, uV} ℂ (levi χ)) [Nontrivial A]

include hG ha in
set_option maxHeartbeats 1400000 in
/-- The open conull locus of normalizer-regular twists in the parameter
group of a dynamic Levi. -/
theorem exists_openConullRegularTwists_dynamic
    (ω : Subgroup.center (levi χ) →* ℂˣ) (hω : A.HasCentralCharacter ω)
    (meas : Measure (unitaryUnramifiedCharacters (normCharacters χ))) [meas.IsHaarMeasure] :
    ∃ U : Set (unitaryUnramifiedCharacters (normCharacters χ)),
      IsOpen U ∧ (∀ᵐ z ∂meas, z ∈ U) ∧
      ∀ z ∈ U, IsNormalizerRegular (twistObject χ (unitaryParameter χ z) A) := by
  let d := parabolicData χ χ hG rfl T a ha
  have hω' := hasCentralCharacter_representationOfEq (leviPoints_eq χ χ d.realizes) A ω hω
  have := nontrivial_representationOfEq (leviPoints_eq χ χ d.realizes) A
  obtain ⟨U, hU, hconull, hreg⟩ := exists_openConullRegularTwists d.r hG _ _ hω' meas
  refine ⟨U, hU, hconull, fun z hz => ?_⟩
  apply isNormalizerRegular_twistObject_of_presentation χ A d z
  rw [characterComparison_parabolicData χ χ d]
  exact hreg z hz

end Langlands.Plancherel.DynamicRegularUnitaryInduction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open InvariantComparison UnramifiedOperatorFamily
open ActualConjugateLeviCoherence (LeviNormalization)
open DynamicRegularUnitaryInduction (exists_openConullRegularTwists_dynamic)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme}
  {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (t : RationalSemistandardTheta.{u, uV} a ha mu)
  (r : CocharacterPresentation hG t.1)

include r in
set_option maxHeartbeats 2000000 in
/-- On almost every point of the intrinsic orbit, every actual inducing
representative is normalizer regular. -/
theorem ae_normalizerRegularRepresentative :
    ∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t,
      ∀ A : Representatives a ha mu t, GlobalSynthesis.componentOrbitPoint a ha mu t A = ω →
        IsNormalizerRegular A.val.obj := by
  let m := chosenLeviModel t.1
  let π := base a ha mu t
  let B := SmoothRep.pullback r.literalLeviHomeomorph π.obj
  let L := r.leviNormalization m (a t.1) (ha t.1) (mu t.1) π
    (orbitRepresentative_isSquareIntegrable m (a t.1) (ha t.1) (mu t.1) t.2)
  have : Nontrivial B := by
    by_contra h
    have : Subsingleton B := not_nontrivial_iff_subsingleton.mp h
    let := L.irreducible
    exact (bot_ne_top : (⊥ : Subrepresentation B.representation) ≠ ⊤)
      (Subrepresentation.ext (Subsingleton.elim _ _))
  obtain ⟨c, _⟩ := L.squareIntegrable.2
  obtain ⟨Z, b, hb, _⟩ := L.splitCenter
  let Ψ := characterRestrictEquiv m r
  let haar := SourceMeasure.unitaryCharacterHaar m (a t.1) (ha t.1) (hindex t.1)
  let meas := Measure.map Ψ haar
  have : meas.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map haar Ψ
  obtain ⟨U, hU, hUae, hreg⟩ :=
    exists_openConullRegularTwists_dynamic r.hom hG hb B c.character c.acts meas
  have hE : IsOpen (Ψ ⁻¹' U) := hU.preimage Ψ.continuous
  have hEae : ∀ᵐ x ∂haar, x ∈ Ψ ⁻¹' U := ae_of_ae_map Ψ.continuous.aemeasurable hUae
  refine GlobalSynthesis.ae_componentOrbit_of_unitaryOpen a ha mu hindex t hE hEae ?_
  intro x hx A hA
  let eT := m.unitaryCoordinates.toMulEquiv
  let Az := unitaryOrbitParameterRepresentative m.normCharacters π eT (eT x)
  have h1 : GlobalSynthesis.componentOrbitPoint a ha mu t Az =
      discreteSeriesOrbitMap (m.splitCenter (a t.1)) (m.splitCenter_le_center (a t.1) (ha t.1))
        (mu t.1) m.normCharacters (discreteSeriesClass (m.splitCenter (a t.1))
          (m.splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) π
          (orbitRepresentative_isSquareIntegrable m (a t.1) (ha t.1) (mu t.1) t.2))
        (eT.symm (eT x)) := Subtype.ext (Subtype.ext rfl)
  rw [MulEquiv.symm_apply_apply] at h1
  have hclass : (Quotient.mk _ Az.val : SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi t.1)) =
      Quotient.mk _ A.val := congrArg (fun ω => ω.val.val) (h1.trans hA.symm)
  let E := (irreducibleAdmissibleProperty (k := ℂ) (G := levi t.1)).ι.mapIso
    (Classical.choice (Quotient.exact hclass))
  apply isNormalizerRegular_of_iso E
  have hAz := (r.isNormalizerRegular_twistDynamic_iff m π.obj x).mp (hreg (Ψ x) hx)
  change IsNormalizerRegular (π.obj.twist
    (unitaryUnramifiedInclusion m.normCharacters (eT.symm (eT x))).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _))
  rw [MulEquiv.symm_apply_apply]
  exact hAz

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
