import Langlands.Endoscopy.Transfer.ExponentialOrbital
import Langlands.Endoscopy.Tempered.SmallStableStatement
import Langlands.Endoscopy.Tempered.StableDiscriminantStatement

/-! # Stable classes in an invariant exponential chart -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme SimultaneousTransfer Weighted Weighted.RationalLie
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie
attribute [local instance] actualDescentLieTop
universe u

/-- Change of closure for both geometric classes, transport by an ordinary
chart, constancy of the Lie discriminant factor, and simultaneous coverage
of whole regular classes near zero. -/
def StableChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    (∀ x, LieKernel.stable G (AlgebraicClosure F) x =
      LieKernel.stable G (SeparableClosure F) x) ∧
    (∀ g h, geometricConjugate (Iso.refl G) g h ↔ h ∈ Tempered.ChartRows.groupClass G g) ∧
    ∀ {θ : G ≅ G} (L : Chart θ),
    (Tempered.GeometricChartStatement.{u} → ∀ x y : L.U,
      y.val ∈ LieKernel.stable G (AlgebraicClosure F) x.val ↔
        geometricConjugate θ (L.exp x).val (L.exp y).val) ∧
    (IsConnectedReductive G → Tempered.StableDiscriminantStatement.{u} → ∀ x y : L.U,
      geometricConjugate θ (L.exp x).val (L.exp y).val →
        lieDiscriminantFactor F y.val = lieDiscriminantFactor F x.val) ∧
    (IsConnectedReductive G → Tempered.SmallStableStatement.{u} →
      ∀ᶠ x in 𝓝 (⟨0, L.zero⟩ : L.U),
        (∀ y ∈ LieKernel.stable G (AlgebraicClosure F) x.val, LieKernel.Regular G y) →
        LieKernel.stable G (AlgebraicClosure F) x.val ⊆ L.U ∧
        ∀ g, geometricConjugate θ (L.exp x).val g → g ∈ L.V)

end Langlands.Endoscopy.Transfer.Exponential
