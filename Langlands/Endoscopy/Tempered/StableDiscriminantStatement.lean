import Langlands.Endoscopy.Tempered.StableExponentialStatement
import Langlands.Endoscopy.Weighted.JordanDiscriminant

/-! # Discriminant factors on the geometric class of a rational exponential -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open ChartRows CharZeroLocalField
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- The fixed space of a rational exponential is the infinitesimal centralizer.
The whole stable class on the group side is topologically unipotent and has
the same normalized discriminant factor as the base Lie algebra point. -/
def StableDiscriminantStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (x : Space G) (g : rationalPoints G), IsLieExponential G x g →
    LinearMap.ker (1 - (conjugation G g).toLinearEquiv.toLinearMap) =
      LinearMap.ker (LieAlgebra.ad F _ x) ∧
    ∀ h ∈ groupClass G g, IsTopUnipotent (residueChar F) h ∧
      twistedDiscriminantFactor F (conjugation G h).toLinearEquiv = lieDiscriminantFactor F x

end Langlands.Endoscopy.Tempered
