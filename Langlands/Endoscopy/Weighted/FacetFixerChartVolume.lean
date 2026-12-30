import Langlands.Endoscopy.Weighted.FacetRadicalTest
import Langlands.Endoscopy.Weighted.UnipotentRationalJacobian

/-! # The volume identity between the fixer and the depth-zero lattice in a radical chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open GroupScheme.Corepresented GroupScheme.Dynamic.RationalCoordinates
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie ENNReal

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u

/-- In the data of `FixerJacobianStatement`, there are homogeneous polynomial coordinates of
positive degrees on the dynamic unipotent subgroup whose radical chart sends the points of
`U(F)` fixing the position `v` to a set of the same Haar measure as the depth-zero lattice of
the radical at `v`. -/
def FixerChartVolumeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {W : Words I}
    {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → t.Position v →
    ∀ (C : Chart R P) (f : C.Coordinates), C.Realizes t → C.NormalizedBy W →
    ∀ (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
      [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] (w : D.X →ₗ[ℤ] ℤ),
      C.InApartment ν w →
    ∀ {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
      [LocallyOfFiniteType U.X.hom] (u : U ⟶ C.G)
      (hu : (Dynamic.unipotent ν).IsRepresentedBy u),
    ∃ (n : ℕ) (d : Fin n → ℕ) (y : Fin n → coordAlgebra C.G ν), (∀ j, 0 < d j) ∧
      (∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
        (isGrading_unipCoaction (Dynamic.Affine.cocharacter ν)) (d j)) ∧
      ∃ hy : Function.Bijective (MvPolynomial.aeval y :
          MvPolynomial (Fin n) (CommRingCat.of F) →ₐ[CommRingCat.of F] coordAlgebra C.G ν),
        ∀ (dN : Measure (C.radicalLie ν)) [dN.IsAddHaarMeasure],
          dN (RationalDisplacement.radicalChart ν u hu hy ''
              {b | C.Fixes v (rationalPoints.map u b)}) =
            dN {n | n.val ∈ f.lattice v 0}

end Langlands.Endoscopy.Weighted.Facet
