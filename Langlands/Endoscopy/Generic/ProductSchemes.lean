import Langlands.Endoscopy.Generic.CompactProduct

/-! # Stable class coordinates from a product of group schemes -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open BaseChange HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- The two projections determine the Lie coordinates for all regular
stable classes and all compact-normalized kernels with product ambient Haar. -/
def ProductSchemesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (p : H ⟶ L) (q : H ⟶ R),
    (∀ X : Over (Spec (CommRingCat.of F)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    ∃ (e : Space H ≃L[F] (Space L × Space R))
      (d : rationalPoints H ≃ₜ* (rationalPoints L × rationalPoints R)),
      (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) ∧
      (∀ g, d g = (rationalPoints.map p g, rationalPoints.map q g)) ∧
      (∀ x z, e ⁅x, z⁆ = (⁅(e x).1, (e z).1⁆, ⁅(e x).2, (e z).2⁆)) ∧
      (∀ g x, e (g • x) = ((d g).1 • (e x).1, (d g).2 • (e x).2)) ∧
      ∀ {K : Type u} [Field K] [Algebra F K]
        {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ),
        Q.dg.val.map d = A.dg.val.prod B.dg.val →
        (∀ x (hx : Regular H x), ∃ k : HasLargestCompactOpenSubgroup (torus H x),
          (Q.measures x hx).dh = k.haar) →
        (∀ x (hx : Regular L x), ∃ k : HasLargestCompactOpenSubgroup (torus L x),
          (A.measures x hx).dh = k.haar) →
        (∀ x (hx : Regular R x), ∃ k : HasLargestCompactOpenSubgroup (torus R x),
          (B.measures x hx).dh = k.haar) →
        ∀ y, (∀ x ∈ LieKernel.stable H K y,
          Regular H x ∧ Regular L (e x).1 ∧ Regular R (e x).2) → ClassProduct K Q A B e y

end Langlands.Endoscopy.Generic
