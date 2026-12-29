import Langlands.Stabilization.Global.DihedralInterpolation
import Langlands.Stabilization.Global.HeckeLocalProducts
import Langlands.Stabilization.Global.HeckeLocalNonzero
import Langlands.Stabilization.Global.HeckeSeparation

/-! # Separation of constituents in the ordinary dihedral comparison -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global

namespace Langlands.Stabilization.Global

universe k z

/-- For ordinary tests with trivial central subgroup, local unitary
inequivalence is equivalent to local trace separation. With a nonempty
packet it is also equivalent to separation of all tuples by product tests. -/
def DihedralSeparationStatement : Prop :=
  HeckeSeparationStatement → HeckeNonzeroStatement.{z} → HeckeLocalNonzeroStatement.{z} →
  HeckeCorrelationStatement → HeckeLocalProductsStatement.{z} → DihedralInterpolationStatement.{k,z} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {S : Finset (FinitePlace F)} {f : X.Level S} (R : Dihedral.PacketTest.{k,z} X S f),
    IsConnectedReductive X.G → X.D.X = ⊥ → (∀ x, X.D.θ x = x) → (∀ v x, R.σ v x = x) →
    (∀ v a, (R.rep v a).PreservesInner) →
    let distinct := ∀ v, Pairwise (fun a b => ¬ (R.rep v a).hilbert.IsEquivalent (R.rep v b).hilbert)
    (R.Separates ↔ distinct) ∧
    (Nonempty R.Labels → (distinct ↔ ∀ a : R.Labels, ∃ h : R.Tests,
      ∀ b, R.productTrace b h = if b = a then 1 else 0))

end Langlands.Stabilization.Global
