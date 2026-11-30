import Langlands.Representation.CuspidalSupport.BernsteinSupportAssociationReduction
import Langlands.Representation.CuspidalSupport.BernsteinSupportJacquetPresentation
import Langlands.Representation.CuspidalSupport.BernsteinInducedInertiaGeometricExclusion
import Langlands.Representation.CuspidalSupport.RationalSummandEndCenterReduction
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # Renard VI.5.4 and VI.7.1 for the standard Bernstein family: induction and Jacquet support -/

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

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Induction-defined and Jacquet-defined inertial support agree (Renard VI.5.4 and
VI.7.1), from the Library's proofs of represented VI.5.2 and VI.5.4. -/
theorem bernsteinInductionJacquetSupportComparison :
    BernsteinInductionJacquetSupportComparisonStatement.{uF, uV} i ν family := by
  intro s π
  constructor
  · exact bernsteinJacquetInertialSupport_of_support_of_uniqueness i ν family
      (bernsteinInertialSupportUniqueness_of_represented i ν family
        RepresentedParabolic.leviSupercuspidalInductionAssociation) s π
  · rintro ⟨a, ha, hπ, hσ⟩
    obtain ⟨c, -, hc⟩ :=
      exists_bernsteinCuspidalDatum_jacquet_quotient_induction_embedding i ν family π hπ
    have hτ : rationalInertiaBlockProperty (bernsteinLeviScheme i ν c.roots)
        c.representation c.representation := by
      intro D hD hDc
      obtain ⟨e⟩ := NormalHecke.nonempty_iso_of_isSubquotient c.irreducible hD hDc
      exact IsRationalInertiaRelated.of_iso e.symm
    have hexcl := bernsteinJacquetExclusion_of_inertiaBlock_supercuspidal i ν family
      RepresentedParabolic.leviInductionNoSupercuspidalSubquotient c
      c.representation hτ (c.isSupercuspidal i ν family)
    have hexclπ := bernsteinJacquetExclusion_of_isSubquotient i ν family c hexcl
      hc.isSubquotient
    have hrel : IsBernsteinInertiaRelated i ν family c a := by
      by_contra hne
      exact hexclπ a hne hσ
    refine ⟨c, ?_, hπ, hc.isSubquotient⟩
    exact ((bernsteinInertialClass_eq_iff i ν family c a).mpr hrel).trans ha

end Langlands.CuspidalSupport
