import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.Endoscopy.Weighted.JordanDeterminant

/-! # The adjoint discriminant on a small exponential neighborhood -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology
universe u

/-- Group discriminant on the quotient by the fixed space of the adjoint action. -/
def groupDiscriminant {F : Type u} [Field F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (g : rationalPoints G) : F :=
  detModuloKernel (1 - (conjugation G g).toLinearEquiv.toLinearMap)

/-- On all sufficiently small exponential pairs, the adjoint fixed space
is the Lie centralizer and the full absolute discriminants agree. -/
def ChartDiscriminantStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], ∀ᶠ X in 𝓝 (0 : Space G), ∀ g : rationalPoints G,
      IsLieExponential G X g →
      LinearMap.ker (1 - (conjugation G g).toLinearEquiv.toLinearMap) = Cartan G X ∧
      LocalField.residueNormalizedAbsoluteValue F (groupDiscriminant G g) =
        LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F X)

end Langlands.Endoscopy.LieTrace
