import Langlands.Endoscopy.Weighted.FacetRadicalTest

/-! # Jacobian of the radical displacement normalized at the full fixer of a position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie ENNReal

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u

/-- For a chart realizing a transport at a position `v` and a cocharacter in the
apartment, let the Haar measure on the unipotent radical give its intersection
with the full fixer of `v` mass one and the Haar measure on the Lie radical give
the depth-zero lattice at `v` mass one. Then the map `b ↦ b⁻¹ • Z - Z` at a
regular element `Z` of the Levi algebra pushes the first measure to the second
multiplied by the ratio of the discriminant factors. -/
def FixerJacobianStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {W : Words I}
    {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → t.Position v →
    ∀ (C : Chart R P) (f : C.Coordinates), C.Realizes t → C.NormalizedBy W →
    ∀ (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
      [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] (w : D.X →ₗ[ℤ] ℤ),
      C.InApartment ν w →
    ∀ {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ C.G),
      (Dynamic.centralizer ν).IsRepresentedBy l →
    ∀ {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
      [LocallyOfFiniteType U.X.hom] (u : U ⟶ C.G),
      (Dynamic.unipotent ν).IsRepresentedBy u →
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    letI : MeasurableSpace (rationalPoints U) := borel _
    ∀ (du : Measure (rationalPoints U)) [du.IsHaarMeasure],
      du {b | C.Fixes v (rationalPoints.map u b)} = 1 →
    ∀ (dN : Measure (C.radicalLie ν)) [dN.IsAddHaarMeasure],
      dN {n | n.val ∈ f.lattice v 0} = 1 →
    ∀ z : RationalLie.Space L, C.RegularIn R (Lie.targetMapLinear l F z) →
    ∀ m : rationalPoints L,
    ∀ φ : RationalLie.Space C.G → ℝ≥0∞, Measurable φ →
      ∫⁻ b, φ ((rationalPoints.map u b)⁻¹ • Lie.targetMapLinear l F (m⁻¹ • z) -
          Lie.targetMapLinear l F (m⁻¹ • z)) ∂du =
        ENNReal.ofReal (lieDiscriminantFactor F z /
          lieDiscriminantFactor F (Lie.targetMapLinear l F z)) * ∫⁻ n, φ n.val ∂dN

end Langlands.Endoscopy.Weighted.Facet
