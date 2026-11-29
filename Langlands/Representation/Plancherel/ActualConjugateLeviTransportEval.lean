import Langlands.Representation.Plancherel.ActualConjugateLeviRepresentativeTransport

/-! # Values of the representative transport between actual fibers -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.ActualConjugateLeviCoherence

open Aubert.General Induction
open ActualConjugateLeviTensor (coefficientCongr coefficientCongr_eval)
open StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact ActualCommonLeviTensor
open ActualCommonLeviCoherence ActualConjugateLeviTwist

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
set_option hygiene false in
local notation "Gpts" => RationalPoint F G.X

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup Gpts) (P : ParabolicPresentation χ K)

set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "pU" => ActualCommonLeviV3.unitaryParameter χ
set_option hygiene false in
local notation "Tw" A:max z:max => twistObject χ (pU z) A

variable {A B : SmoothRep.{0, u, uV} ℂ (levi χ)}

/-- The representative transport, read in the values of the actual fibers,
applies the product transport of the twisted inducing equivalence. -/
theorem representativeTransport_eval (z w : Xu)
    (e : (Tw A z).representation.Equiv (Tw B w).representation) (v : fiber χ A K P z)
    (x : Gpts × Gpts) :
    fiberEval χ P.cocharacter P.centralizer_eq B (pU w)
        (representativeTransport χ hG K P z w e v) x =
      productCoefficientLeviEquiv e (fiberEval χ P.cocharacter P.centralizer_eq A (pU z) v x) :=
  coefficientCongr_eval (commonDecomposition χ P.cocharacter P.centralizer_eq)
    (radical_isClosed P.cocharacter)
    (DynamicOppositeCanonicalScalar.radical_unimodular P.cocharacter hG) e v x

end Langlands.Plancherel.ActualConjugateLeviCoherence
