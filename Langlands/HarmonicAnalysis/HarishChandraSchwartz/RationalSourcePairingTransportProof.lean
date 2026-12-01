import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceAssociationTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierFiberTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModularNormalizationProof

/-! # Proof of the pairing transport of Remarque VII.2.4

Under the normalization of the quotient Haar measures by the common compact, a
compact Weyl lift preserves the formal degree and the normalized comparison of
sections preserves the inverse-formal-degree pairing at corresponding inducing
representatives (Lemme V.3.1), for every Weyl section comparison datum; in
particular at the source compact. -/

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

local instance pairingTransportParabolicLC {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

local instance pairingTransportLeviLC {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (DynamicOppositeStandardIntertwining.levi χ) :=
  (DynamicOppositeStandardIntertwining.levi_isClosed χ).locallyCompactSpace

section Pairing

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
  [∀ p, (mu p).IsHaarMeasure] [∀ p, (mu p).IsInvInvariant]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}

/-- At one full index, the component pairing at the class of an actual
inducing representative is the inverse-formal-degree product form of the
Fourier fiber, evaluated at the values of the two sections. -/
theorem componentPairing_componentOrbitPoint
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (x : RationalSemistandardTheta.{u, uV} a ha mu)
    (v w : rationalSemistandardThetaComponentSpace a ha mu d x)
    (A : Representatives a ha mu x) :
    C.componentPairing x v w (GlobalSynthesis.componentOrbitPoint a ha mu x A) =
      (rationalSemistandardFourierFiberForm hG a ha mu d hdelta x A).inner (v.val A) (w.val A) :=
  (SourceForm.pairing_representative hG (chosenLeviModel x.1)
    (C.presentation x.1) (d x.1)
    (orbitRepresentative (chosenLeviModel x.1) (a x.1) (ha x.1) (mu x.1) x.2)
    ((chosenLeviModel x.1).splitCenter (a x.1))
    ((chosenLeviModel x.1).splitCenter_le_center (a x.1) (ha x.1)) (mu x.1)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel x.1) (a x.1) (ha x.1) (mu x.1)
      x.2) v w A).trans rfl

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, (mu p).IsInvInvariant] in
/-- The class of every actual inducing representative of a full index lies in
the twist orbit of that index. -/
theorem mk_componentOrbitPoint (x : RationalSemistandardTheta.{u, uV} a ha mu)
    (B : Representatives a ha mu x) :
    (Quotient.mk _ (GlobalSynthesis.componentOrbitPoint a ha mu x B).val :
      OrbitClass (chosenLeviModel x.1) (a x.1) (ha x.1) (mu x.1)) = x.2 :=
  (Quotient.sound (GlobalSynthesis.componentOrbitPoint a ha mu x B).property).trans
    (mk_discreteSeriesClass_orbitRepresentative (chosenLeviModel x.1) (a x.1) (ha x.1)
      (mu x.1) x.2)

/-- The source degree of a full index is the formal degree of each of its
actual inducing representatives. -/
theorem orbitDegree_eq_representative (x : RationalSemistandardTheta.{u, uV} a ha mu)
    (B : Representatives a ha mu x) :
    SourceDegree.orbitDegree (chosenLeviModel x.1) (d x.1) (a x.1) (ha x.1) (mu x.1) x.2 =
      representationFormalDegree ((chosenLeviModel x.1).splitCenter (a x.1))
        ((chosenLeviModel x.1).splitCenter_le_center (a x.1) (ha x.1)) (mu x.1)
        (compactOpenCofinal x.1 (d x.1))
        (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu x B)
        B.val.property.1 :=
  SourceDegree.orbitDegree_eq_representationDegree (chosenLeviModel x.1) (d x.1) (a x.1)
    (ha x.1) (mu x.1) x.2 B.val _ (mk_componentOrbitPoint x B)

/-- Lemme V.3.1 on smooth sections, for the pairing: under the normalization of
the quotient Haar measures by the common compact, the compact Weyl lift
preserves the source degree and the normalized comparison preserves the
inverse-formal-degree pairing at corresponding inducing representatives. -/
theorem pairingTransport_of_modularNormalization
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) :
    C.PairingTransportStatement := by
  intro hn t q n
  refine ⟨?_, fun v w A => ?_⟩
  · obtain ⟨A₀, -⟩ := GlobalSynthesis.componentOrbitPoint_surjective a ha mu t
      ⟨_, MulAction.mem_orbit_self _⟩
    exact (orbitDegree_eq_representative (C.target t q n) (C.representative t q n A₀)).trans
      ((intrinsicWeylFormalDegree_eq C t q n hn A₀).trans
        (orbitDegree_eq_representative t A₀).symm)
  · rw [componentPairing_componentOrbitPoint hdelta C (C.target t q n)
        (C.smoothComparison t q n v) (C.smoothComparison t q n w) (C.representative t q n A),
      componentPairing_componentOrbitPoint hdelta C t v w A,
      C.smoothComparison_apply t q n v A, C.smoothComparison_apply t q n w A]
    exact (rationalSemistandardFourierFiberTransport a ha mu d hdelta C hn t q n A).2
      (v.val A) (w.val A)

end Pairing

/-- The pairing transport of Remarque VII.2.4 at the source compact. -/
theorem rationalSourcePairingTransport :
    RationalSourcePairingTransportStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν _ K hK _ _ T a ha _ _ _ mu _ _ d _ _ C
  exact pairingTransport_of_modularNormalization
    (rationalSemistandardModularNormalization hG hi) C

end Langlands.HarishChandraSchwartz
