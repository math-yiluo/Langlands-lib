import Langlands.CategoryTheory.Renard.ProgeneratorScalarExtension
import Langlands.CategoryTheory.Renard.ProgeneratorChange
import Langlands.Representation.Category.DecompositionProjectionAdjunction
import Langlands.Representation.CuspidalSupport.BernsteinBlockCharacterizationReduction
import Langlands.Representation.CuspidalSupport.BernsteinCuspidalSupportExistence
import Langlands.Representation.CuspidalSupport.BernsteinLeviInertiaProjection
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorProjectiveReduction
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorReduction
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceProof
import Langlands.Representation.CuspidalSupport.RationalSummandInductionMembership
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof
import Langlands.Representation.Aubert.General.InductionColimits
import Langlands.Representation.Aubert.General.InertiaInductionCompression
import Mathlib.CategoryTheory.Adjunction.Restrict

set_option maxHeartbeats 1000000
set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV uC uH

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

private local instance ambientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance fieldT2 : T2Space F := Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
local instance ambientTopology : TopologicalSpace (rationalPoints G) := pointTopology
local instance leviClosedImmersion (roots : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν roots)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν roots)
local instance leviAffine (roots : Finset (SimpleRoot i ν)) :
    IsAffine (bernsteinLeviScheme i ν roots).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν roots)).hom.hom.left
local instance leviFiniteType (roots : Finset (SimpleRoot i ν)) :
    LocallyOfFiniteType (bernsteinLeviScheme i ν roots).X.hom := by
  rw [← (Standard.leviHom i ν (rootSet i ν roots)).hom.hom.w]
  infer_instance
local instance leviTopology (roots : Finset (SimpleRoot i ν)) :
    TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν roots)) :=
  rationalPointTopology F (bernsteinLeviScheme i ν roots).X

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)
  (datum : BernsteinCuspidalDatum.{uF, max uF uV} i ν family)

local notation "LeviScheme" => bernsteinLeviScheme i ν datum.roots
local notation "LeviFactor" => rationalInertiaBlockProperty LeviScheme datum.representation
local notation "AmbientFactor" =>
  bernsteinSaturatedBlockProperty i ν family (bernsteinInertialClass i ν family datum)

variable
  (hCompare : BernsteinInductionJacquetSupportComparisonStatement.{uF, uV} i ν family)
  (hGeom : BernsteinInducedInertiaJacquetExclusion.{uF, uV} i ν family)

def bernsteinInertiaBlockInductionFunctor :
    (LeviFactor).FullSubcategory ⥤ (AmbientFactor).FullSubcategory :=
  (AmbientFactor).lift ((LeviFactor).ι ⋙
    bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family datum.roots)
    (fun source => by
    have hLiteral := bernsteinInduction_inertiaBlock_mem_saturatedBlock
      i ν family (bernsteinCuspidalSupportExistence.{uF, uV} i ν family)
      hCompare hGeom datum source.obj source.property
    intro constituent hIrreducible hSubquotient
    exact hLiteral constituent hIrreducible (SmoothRep.IsSubquotient.of_iso_right hSubquotient
      (bernsteinStandardRepresentedInductionIso i ν family datum.roots source.obj)))

instance bernsteinInertiaBlockInductionFunctor_additive :
    (bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum
      hCompare hGeom).Additive where
  map_add {_ _} _ _ := by
    have : (bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family datum.roots).Additive := by
      unfold bernsteinStandardRepresentedInductionFunctor RepresentedParabolic.leviInductionFunctor
      infer_instance
    apply ObjectProperty.hom_ext
    exact (bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family datum.roots).map_add

private theorem leviInertiaDecomposition :
    Langlands.Renard.IsCategoryDecomposition
      (rationalInertiaDecompositionProperties LeviScheme datum.representation) :=
  bernsteinLevi_isRationalInertiaCategoryDecomposition.{uF, uV} i ν family
    rationalCuspidalInertiaDecomposition.{uF, max uF uV} datum

def bernsteinInertiaProjectedOppositeJacquetFunctor :
    (AmbientFactor).FullSubcategory ⥤ (LeviFactor).FullSubcategory :=
  (AmbientFactor).ι ⋙ bernsteinStandardOppositeJacquetFunctor.{uF, uV} i ν family datum.roots ⋙
    SmoothRep.decompositionProjectionFunctor.{uF, max uF uV, 0}
      (factor := rationalInertiaDecompositionProperties LeviScheme datum.representation)
      (leviInertiaDecomposition.{uF, uV} i ν family datum) true

def bernsteinInertiaBlockInductionAdjunction
    (hAdj : RepresentedParabolic.LeviSecondAdjointnessStatement.{uF, uV}) :
    bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum hCompare hGeom ⊣
      bernsteinInertiaProjectedOppositeJacquetFunctor.{uF, uV} i ν family datum := by
  let ambientAdj := (SmoothRep.decompositionInclusionProjectionAdjunction.{uF, max uF uV, 0}
    (factor := rationalInertiaDecompositionProperties LeviScheme datum.representation)
    (leviInertiaDecomposition.{uF, uV} i ν family datum) true).comp
      (bernsteinStandardSecondAdjunction.{uF, uV} i ν family hAdj datum.roots)
  exact ambientAdj.restrictFullyFaithful (iC := 𝟭 _) (iD := (AmbientFactor).ι)
    (Functor.FullyFaithful.id _) (AmbientFactor).fullyFaithfulι (Iso.refl _) (Iso.refl _)

def bernsteinInertiaInductionEndModuleIso
    (hAdj : RepresentedParabolic.LeviSecondAdjointnessStatement.{uF, uV})
    (generator : (LeviFactor).FullSubcategory)
    [(preadditiveCoyonedaObj generator).IsEquivalence]
    [(preadditiveCoyonedaObj
      ((bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum hCompare hGeom).obj
        generator)).IsEquivalence] :
    (preadditiveCoyonedaObj generator).asEquivalence.inverse ⋙
        bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum hCompare hGeom ⋙
        preadditiveCoyonedaObj
          ((bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum
            hCompare hGeom).obj generator) ≅
      Langlands.Algebra.UnitalScalarExtension.functor.{max uF uV, max uF uV, max uF uV}
        (Langlands.Renard.ProgeneratorTransport.inducedEndRingHom
          (bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum hCompare hGeom)
          generator).op :=
  Langlands.Renard.ProgeneratorTransport.induceEndModuleIso
    (bernsteinInertiaBlockInductionAdjunction.{uF, uV} i ν family datum hCompare hGeom hAdj)
    generator

private theorem coyonedaEquivalence_of_propertyEq
    {C : Type uC} [Category.{uH} C] [Preadditive C] {source target : ObjectProperty C}
    (equality : source = target) (object : C) (hSource : source object) (hTarget : target object)
    (equivalence : (preadditiveCoyonedaObj
      (⟨object, hSource⟩ : source.FullSubcategory)).IsEquivalence) :
    (preadditiveCoyonedaObj (⟨object, hTarget⟩ : target.FullSubcategory)).IsEquivalence := by
  subst equality
  exact equivalence

section Summand

local instance leviLocallyCompact (roots : Finset (SimpleRoot i ν)) :
    LocallyCompactSpace (rationalPoints (bernsteinLeviScheme i ν roots)) := by
  have := (isClosed_levi i ν roots).locallyCompactSpace
  exact (leviRationalPointHomeomorph i ν roots).toHomeomorph.isClosedEmbedding.locallyCompactSpace

local instance leviNonarchimedean (roots : Finset (SimpleRoot i ν)) :
    NonarchimedeanGroup (rationalPoints (bernsteinLeviScheme i ν roots)) := by
  let equivalence := leviRationalPointHomeomorph i ν roots
  have : IsTopologicalGroup (rationalPoints (bernsteinLeviScheme i ν roots)) :=
    Topology.IsInducing.isTopologicalGroup equivalence.toMulEquiv
      equivalence.toHomeomorph.isInducing
  exact NonarchimedeanGroup.nonarchimedean_of_emb equivalence.symm.toMonoidHom
    equivalence.symm.toHomeomorph.isOpenEmbedding

variable (summand : SmoothRep.{0, uF, max uF uV} ℂ
    (Plancherel.rationalCommonNormKernel (bernsteinLeviScheme i ν datum.roots)))
  (irreducibleSummand : summand.IsIrreducible)
  (embedding : summand ⟶ SmoothRep.restrictSubgroup
    (Plancherel.rationalCommonNormKernel (bernsteinLeviScheme i ν datum.roots))
    datum.representation)
  (embedding_injective : Function.Injective (SmoothRep.hom embedding))

local notation "PiD" => rationalNormKernelSummandInduction LeviScheme summand

private def liftedBaseIso :
    datum.representation ≅ rationalInertiaBaseLift LeviScheme datum.representation :=
  SmoothRep.mkIso (SmoothRep.universeLiftEquiv.{uF} datum.representation)

include irreducibleSummand embedding_injective in
private theorem summandInduction_mem_leviFactor : (LeviFactor) PiD := by
  have hRed := (bernsteinStandardRepresentativesGeometric i ν family datum.roots).2.1.isConnectedReductive
  have hLift := rationalSummandInduction_mem_block.{uF, max uF uV}
    LeviScheme hRed datum.representation datum.irreducible summand
    irreducibleSummand embedding embedding_injective
  exact (rationalInertiaBlockProperty_iff_of_related
    (IsRationalInertiaRelated.of_iso (liftedBaseIso.{uF, uV} i ν family datum))).mpr hLift

def bernsteinLeviSummandProgenerator : (LeviFactor).FullSubcategory :=
  ⟨PiD, summandInduction_mem_leviFactor.{uF, uV} i ν family datum summand
    irreducibleSummand embedding embedding_injective⟩

private theorem leviSummandHomEquivalence :
    (preadditiveCoyonedaObj (bernsteinLeviSummandProgenerator.{uF, uV} i ν family datum
      summand irreducibleSummand embedding embedding_injective)).IsEquivalence := by
  let leviTorus := bernsteinLeviTorus i ν datum.roots
  let leviFamily := bernsteinLeviStandardFamily i ν family datum.roots
  have : T2Space (rationalPoints LeviScheme) := rationalPoint_t2Space F LeviScheme
  have := leviFamily.maximalSplitTorus.isSplitSubtorus.mono
  let hRoots := relativeRootSystem F LeviScheme leviFamily.connectedReductive T
    leviTorus leviFamily.maximalSplitTorus
  let := simpleRelativeRootFintype leviTorus hRoots leviFamily.maximalSplitTorus.isSplitSubtorus.1 ν
  have hCuspidal :=
    RepresentedParabolic.isCuspidal_of_all_represented_parabolics_of_standardCocharacter
      leviTorus ν standardCocharacter leviFamily.connectedReductive leviFamily.maximalSplitTorus
      leviFamily.genericCocharacter hRoots leviFamily.closedUnipotent datum.representation
      (datum.isSupercuspidal i ν family)
  obtain ⟨hMem, hEquiv⟩ := rationalSummandHomEquivalence.{uF, max uF uV} F
    LeviScheme leviFamily.connectedReductive T leviTorus leviFamily.maximalSplitTorus
    ν leviFamily.genericCocharacter standardCocharacter hRoots leviFamily.closedUnipotent
    datum.representation datum.irreducible hCuspidal summand irreducibleSummand embedding
    embedding_injective
  have hProperties : rationalInertiaBlockProperty LeviScheme
      (rationalInertiaBaseLift LeviScheme datum.representation) = LeviFactor :=
    funext fun _ => propext (rationalInertiaBlockProperty_iff_of_related
      (IsRationalInertiaRelated.of_iso (liftedBaseIso.{uF, uV} i ν family datum).symm))
  exact coyonedaEquivalence_of_propertyEq hProperties PiD hMem
    (summandInduction_mem_leviFactor.{uF, uV} i ν family datum summand irreducibleSummand embedding
      embedding_injective) hEquiv

variable
  (hIndep : RepresentedParabolic.InducedProgeneratorIndependenceStatement.{uF, max uF uV})
  (hAdj : RepresentedParabolic.LeviSecondAdjointnessStatement.{uF, uV})

include hIndep hAdj in
private theorem inducedSummandHomEquivalence :
    (preadditiveCoyonedaObj
      ((bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum hCompare hGeom).obj
        (bernsteinLeviSummandProgenerator.{uF, uV} i ν family datum summand irreducibleSummand
          embedding embedding_injective))).IsEquivalence := by
  obtain ⟨hMem, hEquiv⟩ := bernsteinBlockHomEquivalence_of_independence.{uF, uV}
    hIndep hAdj RepresentedParabolic.leviInductionNoSupercuspidalSubquotient.{uF, max uF uV}
    F G T i ν family datum summand irreducibleSummand embedding embedding_injective
  let literal : (AmbientFactor).FullSubcategory := ⟨_, hMem⟩
  let represented := (bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family
    datum hCompare hGeom).obj
      (bernsteinLeviSummandProgenerator.{uF, uV} i ν family datum summand irreducibleSummand embedding
        embedding_injective)
  let comparison : represented ≅ literal :=
    (AmbientFactor).isoMk
      (bernsteinStandardRepresentedInductionIso.{uF, uV} i ν family datum.roots PiD)
  have : (preadditiveCoyonedaObj literal).IsEquivalence := hEquiv
  exact Langlands.Renard.ProgeneratorTransport.isEquivalence_coyoneda_of_iso comparison.symm

def bernsteinSummandInductionEndModuleIso :
    let generator := bernsteinLeviSummandProgenerator.{uF, uV} i ν family datum summand
      irreducibleSummand embedding embedding_injective
    let induction := bernsteinInertiaBlockInductionFunctor.{uF, uV} i ν family datum hCompare hGeom
    letI := leviSummandHomEquivalence.{uF, uV} i ν family datum summand irreducibleSummand
      embedding embedding_injective
    (preadditiveCoyonedaObj generator).asEquivalence.inverse ⋙ induction ⋙
        preadditiveCoyonedaObj (induction.obj generator) ≅
      Langlands.Algebra.UnitalScalarExtension.functor.{max uF uV, max uF uV, max uF uV}
        (Langlands.Renard.ProgeneratorTransport.inducedEndRingHom induction generator).op := by
  letI := leviSummandHomEquivalence.{uF, uV} i ν family datum summand irreducibleSummand embedding
    embedding_injective
  letI := inducedSummandHomEquivalence.{uF, uV} i ν family datum hCompare hGeom summand
    irreducibleSummand embedding embedding_injective hIndep hAdj
  exact bernsteinInertiaInductionEndModuleIso.{uF, uV} i ν family datum hCompare hGeom hAdj
    (bernsteinLeviSummandProgenerator.{uF, uV} i ν family datum summand irreducibleSummand
      embedding embedding_injective)

end Summand

end Langlands.CuspidalSupport
