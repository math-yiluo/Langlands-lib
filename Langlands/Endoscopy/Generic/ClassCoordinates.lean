import Langlands.Endoscopy.Generic.StableProduct

/-! # Stable class coordinates from product adjoint actions and Haar measures -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option maxHeartbeats 1200000 in
/-- Derive the orbit and quotient identifications from rational and geometric
product actions and the Haar normalizations before passage to the quotient. -/
def ClassCoordinatesStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [Algebra F K] {H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (e : Space H ≃L[F] (Space L × Space R))
    (φ : (rationalPoints L × rationalPoints R) ≃ₜ* rationalPoints H)
    (φK : (GeometricLie.Points K L × GeometricLie.Points K R) ≃* GeometricLie.Points K H)
    (E : Additive (lieKernel H K) ≃ₗ[K] (Additive (lieKernel L K) × Additive (lieKernel R K))),
    (∀ x z, e ⁅x, z⁆ = (⁅(e x).1, (e z).1⁆, ⁅(e x).2, (e z).2⁆)) →
    (∀ g x, e (φ g • x) = (g.1 • (e x).1, g.2 • (e x).2)) →
    (∀ x, E (GeometricLie.extend K H x).val =
      ((GeometricLie.extend K L (e x).1).val, (GeometricLie.extend K R (e x).2).val)) →
    (∀ g v, E (adjoint H K (φK g) v) =
      (adjoint L K g.1 (E v).1, adjoint R K g.2 (E v).2)) →
    (A.dg.val.prod B.dg.val).map φ = Q.dg.val →
    ∀ y, (∀ x ∈ LieKernel.stable H K y, ∃ (hx : Regular H x)
      (hl : Regular L (e x).1) (hr : Regular R (e x).2),
      ((A.measures _ hl).dh.prod (B.measures _ hr).dh).map
        (fun t => φ (t.1.val, t.2.val)) = (Q.measures x hx).dh.map Subtype.val) →
    ClassProduct K Q A B e y

end Langlands.Endoscopy.Generic
