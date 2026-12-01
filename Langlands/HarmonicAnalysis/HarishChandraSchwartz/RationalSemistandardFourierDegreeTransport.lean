import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCovariance
import Langlands.Representation.Plancherel.ActualConjugateLeviTranslationPreservation

/-! # Formal degrees in the actual semistandard Weyl comparison -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open InvariantComparison WeylOrbits WeylComparison WeylSections
open ActualConjugateLeviCoherence
open ActualCommonLeviTensor (twistObject)
open ActualCommonLeviV3 (unitaryParameter unitaryTwist_squareIntegrable unitaryTwist_irreducible)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open DynamicOppositeStandardIntertwining (normCharacters parameterTransport)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable LeviNormalization.quotientBorel
  LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

private theorem unitaryTwistDegree_eq {χ : Cochar}
    {B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ)}
    (D : LeviNormalization χ B)
    (hcof : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (z : unitaryUnramifiedCharacters (normCharacters χ)) :
    representationFormalDegree D.center D.central D.quotientMeasure hcof
      (unitaryTwist_squareIntegrable χ B D.center D.central D.quotientMeasure D.squareIntegrable z)
      (unitaryTwist_irreducible χ B D.irreducible z) =
    representationFormalDegree D.center D.central D.quotientMeasure hcof
      D.squareIntegrable D.irreducible :=
  representationFormalDegree_unitaryTwist D.center D.central D.quotientMeasure hcof
    (parameterTransport χ (unitaryParameter χ z)).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _) (ActualCommonLeviV3.unitary_parameter_norm χ z)
    D.squareIntegrable D.irreducible

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {Z : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (Z p).toGrp ⟶ (chosenLeviModel p).scheme}
  {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure] [∀ p, (mu p).IsInvInvariant]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  {hG : IsConnectedReductive G}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  (t : RationalSemistandardTheta.{u, uV} a ha mu)

set_option hygiene false in
set_option quotPrecheck false in
local notation "Center" p:max => (chosenLeviModel p).splitCenter (a p)
set_option hygiene false in
set_option quotPrecheck false in
local notation "central" p:max => (chosenLeviModel p).splitCenter_le_center (a p) (ha p)
set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "χ" => (r).hom
set_option hygiene false in
local notation "D" => C.normalization t
set_option hygiene false in
local notation "B" A:max => dynamicInducing (r) (A).val.obj

private theorem sourceInducingFormalDegree_eq (hn : SourceMeasure.IntrinsicQuotientNormalization a mu d)
    (A : Representatives a ha mu t)
    (hsq : IsSquareIntegrableModCentralSubgroup (D).center (D).central
      (B A).representation (D).quotientMeasure)
    (hi : (B A).representation.IsIrreducible)
    (hcof : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ)) :
    representationFormalDegree (D).center (D).central (D).quotientMeasure hcof hsq hi =
    representationFormalDegree (Center t.1) (central t.1) (mu t.1) (compactOpenCofinal t.1 (d t.1))
      (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) A.val.property.1 := by
  have hE : conjugationEquiv 1 (reverseLeviMembership (r)) = (r).literalLeviHomeomorph := by
    apply ContinuousMulEquiv.ext
    intro x
    apply Subtype.ext
    simp only [conjugationEquiv_apply, CocharacterPresentation.literalLeviHomeomorph_coe,
      inv_one, one_mul, mul_one]
  have compare
      (e : DynamicOppositeStandardIntertwining.levi χ ≃ₜ* levi t.1) (he : e = (r).literalLeviHomeomorph)
      (hs : IsSquareIntegrableModCentralSubgroup (D).center (D).central
        (SmoothRep.pullback e A.val.obj).representation (D).quotientMeasure)
      (hirr : (SmoothRep.pullback e A.val.obj).representation.IsIrreducible) :
      representationFormalDegree (D).center (D).central (D).quotientMeasure hcof hs hirr =
      representationFormalDegree (Center t.1) (central t.1) (mu t.1) (compactOpenCofinal t.1 (d t.1))
        (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) A.val.property.1 := by
    subst e
    exact (representationFormalDegree_smoothPullback (r).literalLeviHomeomorph A.val.obj
      (Center t.1) (central t.1) (D).center (D).central
      (SourceMeasure.comparisonCenter_map C t) (mu t.1) (D).quotientMeasure
      (SourceMeasure.comparisonQuotientHaar_map C t hn) (compactOpenCofinal t.1 (d t.1)) hcof
      (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) A.val.property.1 hs hirr).symm
  exact compare _ hE hsq hi

variable (q : SemistandardSpectralIndex i) (n : C.Lift t q)

set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "nK" => compactPoint (C.centralizer_le t.1) K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter χ g
set_option hygiene false in
local notation "Bg" A:max => conjugateRepresentation χ g (B A)
set_option hygiene false in
local notation "tq" => C.target t q n
set_option hygiene false in
local notation "Aq" A:max => C.representative t q n A

/-- A compact Weyl lift preserves the formal degree for the normalized quotient measures. -/
theorem intrinsicWeylFormalDegree_eq (hn : SourceMeasure.IntrinsicQuotientNormalization a mu d)
    (A : Representatives a ha mu t) :
    representationFormalDegree (Center q) (central q) (mu q) (compactOpenCofinal q (d q))
      (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu (tq) (Aq A))
      (Aq A).val.property.1 =
    representationFormalDegree (Center t.1) (central t.1) (mu t.1) (compactOpenCofinal t.1 (d t.1))
      (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) A.val.property.1 := by
  let hc := liftConjugatesLevi (C.centralizer_le t.1) K n
  let e := Association.leviPointConjugation hc
  have hcenter : (Center q).map e.symm.toMonoidHom = Center t.1 :=
    (Subgroup.map_symm_eq_iff_map_eq (e := e.toMulEquiv) (Center t.1)).mpr
      (Association.splitCenter_map_leviPointConjugation hc (chosenLeviModel t.1)
        (chosenLeviModel q) (a t.1) (ha t.1) (a q) (ha q))
  have compare (f : levi q ≃ₜ* levi t.1) (hf : f = e.symm)
      (hs : IsSquareIntegrableModCentralSubgroup (Center q) (central q)
        (SmoothRep.pullback f A.val.obj).representation (mu q))
      (hi : (SmoothRep.pullback f A.val.obj).representation.IsIrreducible) :
      representationFormalDegree (Center q) (central q) (mu q) (compactOpenCofinal q (d q)) hs hi =
      representationFormalDegree (Center t.1) (central t.1) (mu t.1) (compactOpenCofinal t.1 (d t.1))
        (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) A.val.property.1 := by
    subst f
    exact (representationFormalDegree_smoothPullback e.symm A.val.obj
      (Center t.1) (central t.1) (Center q) (central q) hcenter (mu t.1) (mu q)
      (SourceMeasure.weylQuotientHaar_map C t q n hn)
      (compactOpenCofinal t.1 (d t.1)) (compactOpenCofinal q (d q))
      (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) A.val.property.1 hs hi).symm
  exact compare _ (leviPullback_eq (C.centralizer_le t.1) K n)
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu (tq) (Aq A)) (Aq A).val.property.1

variable (A : Representatives a ha mu t)
  (hsq : IsSquareIntegrableModCentralSubgroup (D).center (D).central
    (B A).representation (D).quotientMeasure)
  (hi : (B A).representation.IsIrreducible)

set_option hygiene false in
local notation "Db" => normalizationAt (D) (B A) hsq hi

/-- The source unitary fiber uses the same formal degree in the dynamic and
intrinsic presentations, for the Haar measure on the actual split quotient. -/
theorem sourceFiberFormalDegree_eq
    (hn : SourceMeasure.IntrinsicQuotientNormalization a mu d)
    (hcof : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ)) :
    representationFormalDegree (Db).center (Db).central (Db).quotientMeasure hcof
      (unitaryTwist_squareIntegrable χ (B A) (Db).center (Db).central (Db).quotientMeasure
        (Db).squareIntegrable 1)
      (unitaryTwist_irreducible χ (B A) (Db).irreducible 1) =
    representationFormalDegree (Center t.1) (central t.1) (mu t.1) (compactOpenCofinal t.1 (d t.1))
      (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) A.val.property.1 :=
  (unitaryTwistDegree_eq (Db) hcof 1).trans (sourceInducingFormalDegree_eq C t hn A hsq hi hcof)

/-- The target unitary fiber uses the intrinsic formal degree of the
Weyl-conjugate representative. Both quotient Haar comparisons are exact. -/
theorem targetFiberFormalDegree_eq
    (hn : SourceMeasure.IntrinsicQuotientNormalization a mu d)
    (Dg : LeviNormalization χg (Bg A)) (hcompat : CompatibleHaar χ (B A) K nK (Db) Dg)
    (hcof : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (hcofg : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χg)) :
    representationFormalDegree Dg.center Dg.central Dg.quotientMeasure hcofg
      (unitaryTwist_squareIntegrable χg (Bg A) Dg.center Dg.central Dg.quotientMeasure
        Dg.squareIntegrable (zg 1))
      (unitaryTwist_irreducible χg (Bg A) Dg.irreducible (zg 1)) =
    representationFormalDegree (Center q) (central q) (mu q) (compactOpenCofinal q (d q))
      (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu (tq) (Aq A))
      (Aq A).val.property.1 := by
  have hconj :=
    representationFormalDegree_conjugate χ (B A) K nK (Db) Dg hcompat (B A) hsq hi
      Dg.squareIntegrable Dg.irreducible
  exact (unitaryTwistDegree_eq Dg hcofg (zg 1)).trans
    (hconj.trans ((sourceInducingFormalDegree_eq C t hn A hsq hi hcof).trans
      (intrinsicWeylFormalDegree_eq C t q n hn A).symm))

end Langlands.HarishChandraSchwartz.RationalSemistandard
