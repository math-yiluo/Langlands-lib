import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceAssociationTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierFiberTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModularNormalizationProof

/-! # Proof of the coefficient transport of Remarque VII.2.4

The normalized comparison of sections along a compact Weyl lift preserves the
coefficient `E_P^G` at corresponding inducing representatives (Lemme V.3.1),
for every Weyl section comparison datum; in particular at the source compact. -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.WeylComparison
open RationalSemistandard.InvariantComparison (Representatives)
open RationalSemistandard.WeylSections (normalizationAt)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  ActualConjugateLeviCoherence.LeviNormalization.normal
  ActualConjugateLeviCoherence.LeviNormalization.quotientMeasurable
  ActualConjugateLeviCoherence.LeviNormalization.quotientBorel
  ActualConjugateLeviCoherence.LeviNormalization.quotientHaar
  ActualConjugateLeviCoherence.LeviNormalization.quotientInversion
  SourceMeasure.modelAffineHom SourceMeasure.modelAffine SourceMeasure.modelTopology

local instance coefficientTransportParabolicLC {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

local instance coefficientTransportLeviLC {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (DynamicOppositeStandardIntertwining.levi χ) :=
  (DynamicOppositeStandardIntertwining.levi_isClosed χ).locallyCompactSpace

section Coefficient

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {Z : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (Z p).toGrp ⟶ (chosenLeviModel p).scheme}
  {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- At one full index, the component coefficient at the class of an actual
inducing representative is the Fourier fiber coefficient `E_P^G` of the value
of the section at that representative. -/
theorem componentCoefficient_componentOrbitPoint
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (x : RationalSemistandardTheta.{u, uV} a ha mu)
    (v : rationalSemistandardThetaComponentSpace a ha mu d x)
    (A : Representatives a ha mu x) :
    C.componentCoefficient x v (GlobalSynthesis.componentOrbitPoint a ha mu x A) =
      rationalSemistandardFourierFiberCoefficient hG a ha mu d hdelta x A (v.val A) :=
  (SourcePacket.coefficientMap_representative hG (chosenLeviModel x.1)
    (C.presentation x.1) (d x.1)
    (orbitRepresentative (chosenLeviModel x.1) (a x.1) (ha x.1) (mu x.1) x.2)
    ((chosenLeviModel x.1).splitCenter (a x.1))
    ((chosenLeviModel x.1).splitCenter_le_center (a x.1) (ha x.1)) (mu x.1)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel x.1) (a x.1) (ha x.1) (mu x.1)
      x.2) v A).trans rfl

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Lemme V.3.1 in one fiber: the actual normalized comparison preserves the
Fourier fiber coefficient `E_P^G`. This is the coefficient half of
`rationalSemistandardFourierFiberTransport`, which needs neither inversion
invariance nor the normalization of the quotient measures. -/
theorem fiberCoefficient_fiberComparison
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (t : RationalSemistandardTheta.{u, uV} a ha mu) (q : SemistandardSpectralIndex i)
    (n : C.Lift t q) (A : Representatives a ha mu t)
    (w : RationalSemistandard.WeylSections.orbitFiber A.val) :
    rationalSemistandardFourierFiberCoefficient hG a ha mu d hdelta (C.target t q n)
        (C.representative t q n A) (C.fiberComparison t q n A w) =
      rationalSemistandardFourierFiberCoefficient hG a ha mu d hdelta t A w := by
  obtain ⟨hB, hi, Dg, U, hT⟩ := (C.fiberComparison_isActual t q n).2 A
  obtain ⟨-, -, -, -, -, hPCF⟩ := U.property
  obtain ⟨-, hcoef, -⟩ := hPCF 1
  rw [eq_of_heq hT]
  have h := fiberCoefficient_comparisonAtOne a ha mu d hdelta C t q n A hB hi Dg
    (by with_reducible exact U.val) (by with_reducible exact hcoef) w
  exact h

/-- Lemme V.3.1 on smooth sections: the normalized comparison of sections
preserves the coefficient `E_P^G` at corresponding inducing representatives. -/
theorem coefficientTransport_of_modularNormalization
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) :
    C.CoefficientTransportStatement := by
  intro t q n v A
  rw [componentCoefficient_componentOrbitPoint hdelta C (C.target t q n)
      (C.smoothComparison t q n v) (C.representative t q n A),
    componentCoefficient_componentOrbitPoint hdelta C t v A,
    C.smoothComparison_apply t q n v A]
  exact fiberCoefficient_fiberComparison hdelta C t q n A (v.val A)

end Coefficient

/-- The coefficient transport of Remarque VII.2.4 at the source compact. -/
theorem rationalSourceCoefficientTransport :
    RationalSourceCoefficientTransportStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν _ K hK _ _ T a ha _ _ _ mu _ d _ _ C
  exact coefficientTransport_of_modularNormalization
    (rationalSemistandardModularNormalization hG hi) C

end Langlands.HarishChandraSchwartz
