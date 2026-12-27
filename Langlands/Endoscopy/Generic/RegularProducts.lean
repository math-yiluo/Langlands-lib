import Langlands.Endoscopy.LieKernel.Analysis

/-! # Regular Lie elements in stable classes and products -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- The multiplicity of zero in the characteristic polynomial of the adjoint operator. -/
def adZeroMultiplicity {F : Type u} [Field F] (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (x : Space H) : ℕ :=
  (LieAlgebra.ad F (Space H) x).charpoly.natTrailingDegree

/-- For connected reductive groups in characteristic zero, regularity is
minimal zero multiplicity, is stable under geometric conjugacy, and splits
under Lie product coordinates. -/
def RegularProductsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom], IsConnectedReductive H →
    (∀ y, Regular H y ↔ ∀ z, adZeroMultiplicity H y ≤ adZeroMultiplicity H z) ∧
    (∀ (K : Type u) [Field K] [Algebra F K] (y x : Space H), x ∈ stable H K y →
      adZeroMultiplicity H x = adZeroMultiplicity H y ∧ (Regular H x ↔ Regular H y)) ∧
    ∀ {L R : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
      [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom],
      IsConnectedReductive L → IsConnectedReductive R →
      ∀ e : Space H ≃L[F] (Space L × Space R),
        (∀ x z, e ⁅x, z⁆ = (⁅(e x).1, (e z).1⁆, ⁅(e x).2, (e z).2⁆)) →
        ∀ y, adZeroMultiplicity H y =
          adZeroMultiplicity L (e y).1 + adZeroMultiplicity R (e y).2 ∧
          (Regular H y ↔ Regular L (e y).1 ∧ Regular R (e y).2)

end Langlands.Endoscopy.Generic
