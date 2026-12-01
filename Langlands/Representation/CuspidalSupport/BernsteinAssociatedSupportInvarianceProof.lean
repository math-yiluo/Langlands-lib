import Langlands.Representation.CuspidalSupport.BernsteinSupportInvarianceReduction
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # Renard VI.5.4 for the standard Bernstein family: invariance under association -/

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
/-- Associated cuspidal data of the standard family have normalized inductions with the same
irreducible subquotients (Renard VI.5.4), from the Library's proof of represented VI.5.4. -/
theorem bernsteinAssociatedSupportInvariance :
    BernsteinAssociatedSupportInvarianceStatement.{uF, uV} i ν family :=
  bernsteinAssociatedSupportInvariance_of_represented i ν family
    RepresentedParabolic.leviSupercuspidalInductionAssociation

end Langlands.CuspidalSupport
