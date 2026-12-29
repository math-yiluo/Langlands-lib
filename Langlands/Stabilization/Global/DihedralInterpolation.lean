import Langlands.Stabilization.Global.DihedralComparison
import Langlands.Stabilization.Global.HeckeSphericalTensor
import Langlands.Representation.RealReductive.Representation

/-! # A local operator criterion for the split dihedral comparison -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.RealReductive

namespace Langlands.Stabilization.Global

universe k z

namespace TestAction

variable {H : Type} [Group H] [TopologicalSpace H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}

/-- Forget the test operators, retaining the given continuous action. -/
def hilbert (T : TestAction.{z} M Q) : HilbertRepresentation.{0,z} H where
  Space := T.V
  action := T.π
  continuous_action := T.continuous

/-- A common test realizes convolution of a test with a point mass and
its adjoint, simultaneously throughout the family. -/
def ClosedUnderProducts {I : Type k} (T : I → TestAction.{z} M Q) : Prop :=
  ∀ (f : Q) (g : H), ∃ h : Q, ∀ i,
    (T i).act h = (T i).act f ∘L (T i).π g ∘L ((T i).act f).adjoint

end TestAction

/-- The local characters give individual tests precisely for a list of
inequivalent representations in which each test action is nonzero, assuming
unitarity and closure under the indicated translated products. -/
def DihedralInterpolationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {S : Finset (FinitePlace F)} {f : X.Level S} (R : Dihedral.PacketTest.{k,z} X S f),
    (∀ v a, (R.rep v a).PreservesInner) →
    (∀ v, TestAction.ClosedUnderProducts (R.rep v)) →
    (R.Separates ↔ ∀ v,
      Pairwise (fun a b => ¬ (R.rep v a).hilbert.IsEquivalent (R.rep v b).hilbert) ∧
      ∀ a, ∃ p, (R.rep v a).act p ≠ 0)

end Langlands.Stabilization.Global
