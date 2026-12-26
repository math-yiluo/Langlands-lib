import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.Representation.Hecke.TestFunction

/-! # Normalized Lie orbital integrals in product coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration ActionOrbital
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- The quotient measures agree under a product parametrization of the orbit.
The parametrization is required to respect the evaluation maps into the Lie algebras. -/
def ProductQuotient {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (e : Space H ≃L[F] (Space L × Space R)) (x : Space H) (hx : Regular H x)
    (hl : Regular L (e x).1) (hr : Regular R (e x).2) : Prop :=
  ∃ d : (LeftQuotient (torus L (e x).1) × LeftQuotient (torus R (e x).2)) ≃ᵐ
      LeftQuotient (torus H x),
    (Q.measures x hx).ν = ((A.measures _ hl).ν.prod (B.measures _ hr).ν).map d ∧
    ∀ q, e (orbitFunction (rationalPoints H) x id (d q)) =
      (orbitFunction (rationalPoints L) (e x).1 id q.1,
        orbitFunction (rationalPoints R) (e x).2 id q.2)

/-- Both the absolute square root of the Lie discriminant and the normalized
orbital integral of a tensor test factor in Lie product coordinates. -/
def ProductOrbitalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (e : Space H ≃L[F] (Space L × Space R)),
    (∀ x y, e ⁅x, y⁆ = (⁅(e x).1, (e y).1⁆, ⁅(e x).2, (e y).2⁆)) →
    ∀ x, lieDiscriminantFactor F x = lieDiscriminantFactor F (e x).1 * lieDiscriminantFactor F (e x).2 ∧
      ∀ {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
        (hx : Regular H x) (hl : Regular L (e x).1) (hr : Regular R (e x).2),
        ProductQuotient Q A B e x hx hl hr →
        ∀ f g, Q.J x (Hecke.TestFunction.pullback e.toHomeomorph (SchwartzBruhat.tensor f g)) =
          A.J (e x).1 f * B.J (e x).2 g

end Langlands.Endoscopy.Generic
