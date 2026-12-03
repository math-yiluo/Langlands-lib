import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.Covering.BrylinskiDeligne.MatsumotoKernel
import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.KTheory.MilnorK2
import Langlands.LinearAlgebra.FiniteCartanClassificationStatement
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Matsumoto's kernel for pinned groups in rank at least two

Matsumoto's Corollary 5.11 (printed pp. 30–31, PDF pp. 31–32) identifies the kernel
of the Steinberg projection over an infinite field. Theorem 5.10 gives its symbol
normalization by the torus defects at the long simple roots.
-/

universe u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.KTheory

/-- For a split simply connected group with an indecomposable root system of rank at
least two over an infinite field, the Steinberg projection has central kernel. The
kernel is identified by the long simple root defects with the symplectic cocycle
group in type `C` and with Milnor `K₂` in the other types. -/
def PinnedHigherRankMatsumotoKernelStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → p.base.cartanMatrix.IsIndecomposable → 2 ≤ p.base.support.card →
    Infinite k →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k),
      let projection := pinnedSteinbergProjection p M .atLeastTwo
      let longSimpleRoots : Set p.rootIndex :=
        {a | a ∈ p.base.support ∧ ∀ b : p.rootIndex,
          (p.rootDatum.pairing b a).natAbs ≤ (p.rootDatum.pairing a b).natAbs}
      let symplecticType : Prop :=
        ∃ n : ℕ, 2 ≤ n ∧ Langlands.LinearAlgebra.FiniteCartanMatrix.HasCartanMatrix
          p.base.cartanMatrix (CartanMatrix.C n)
      (symplecticType → SteinbergGroup.HasMatsumotoKernel projection longSimpleRoots
        (SymplecticSteinbergK2.symbol (F := k))) ∧
      (¬ symplecticType → SteinbergGroup.HasMatsumotoKernel projection longSimpleRoots
        (MilnorK2.symbol k))

end Langlands.Covering.BrylinskiDeligne
