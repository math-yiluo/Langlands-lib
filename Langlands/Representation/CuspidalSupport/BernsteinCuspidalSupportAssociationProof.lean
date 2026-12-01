import Langlands.Representation.CuspidalSupport.BernsteinSupportAssociationReduction
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # Renard VI.5.4 for the standard Bernstein family: association -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

-- Morphisms of group schemes are elaborated through `Category.toCategoryStruct`, as in
-- `BernsteinSupportComparison`, so that the theorem's type is syntactically the statement's.
attribute [-instance] CategoryTheory.catToReflQuiver

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

attribute [local instance] bernsteinComparisonAmbientAffine bernsteinComparisonAmbientTopology
  bernsteinComparisonLeviClosedImmersion bernsteinComparisonLeviAffine
  bernsteinComparisonLeviFiniteType bernsteinComparisonLeviTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

omit [LocallyOfFiniteType G.X.hom] in
/-- Cuspidal data of the standard family whose normalized inductions share an irreducible
subquotient are associated (Renard VI.5.4), from the Library's proof of represented VI.5.4. -/
theorem bernsteinCuspidalSupportAssociation :
    BernsteinCuspidalSupportAssociationStatement.{uF, uV} i ν family :=
  bernsteinCuspidalSupportAssociation_of_represented i ν family
    RepresentedParabolic.leviSupercuspidalInductionAssociation

end Langlands.CuspidalSupport
