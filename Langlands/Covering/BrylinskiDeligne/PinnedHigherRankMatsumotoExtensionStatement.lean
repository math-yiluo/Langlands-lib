import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.KTheory.MilnorK2
import Langlands.LinearAlgebra.FiniteCartanClassificationStatement
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Central extensions with a prescribed Steinberg cocycle in rank at least two

Matsumoto's Theorem 5.10 (printed p. 30, PDF p. 31) identifies the central extensions of
the rational points of a split simply connected group over an infinite field by the
Steinberg cocycles at a long root. Its surjective half, proved in §§6–7 (printed
pp. 33–47), constructs for each Steinberg cocycle (bilinear outside symplectic type) a
central extension with that cocycle. This file states that half for pinned groups in
rank at least two, with the cocycle read off a homomorphism from the Steinberg group
into the extension.
-/

universe u v

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.KTheory

attribute [local instance] SplitPinning.isReduced

/-- For a split simply connected group with an indecomposable root system of rank at
least two over an infinite field, every Steinberg cocycle in symplectic type, and every
Steinberg symbol in the other types, with values in a commutative group `A` is the
Steinberg cocycle of a central extension of the rational points by `A`: there is a
homomorphism from the Steinberg group into the extension over the projection which
sends each torus defect at a long simple root to the included value of the cocycle. -/
def PinnedHigherRankMatsumotoExtensionStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → p.base.cartanMatrix.IsIndecomposable → 2 ≤ p.base.support.card →
    Infinite k →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)
      (A : Type v) [CommGroup A],
      let projection := pinnedSteinbergProjection p M .atLeastTwo
      let longSimpleRoots : Set p.rootIndex :=
        {a | a ∈ p.base.support ∧ ∀ b : p.rootIndex,
          (p.rootDatum.pairing b a).natAbs ≤ (p.rootDatum.pairing a b).natAbs}
      let symplecticType : Prop :=
        ∃ n : ℕ, 2 ≤ n ∧ Langlands.LinearAlgebra.FiniteCartanMatrix.HasCartanMatrix
          p.base.cartanMatrix (CartanMatrix.C n)
      let IsRealized (c : kˣ → kˣ → A) : Prop :=
        ∃ (E : Type (max u v)) (_ : Group E) (incl : A →* E) (q : E →* rationalPoints G)
          (f : SteinbergGroup k (chevalleySteinbergData D .atLeastTwo) →* E),
          Function.Injective incl ∧ Function.Surjective q ∧ q.ker = incl.range ∧
          incl.range ≤ Subgroup.center E ∧ q.comp f = projection ∧
          ∀ α ∈ longSimpleRoots, ∀ a b : kˣ,
            f (SteinbergGroup.torusDefect (chevalleySteinbergData D .atLeastTwo) α a b) =
              incl (c a b)
      (symplecticType → ∀ c : SteinbergCocycle k A, IsRealized c) ∧
      (¬ symplecticType → ∀ s : SteinbergSymbol k A, IsRealized s)

end Langlands.Covering.BrylinskiDeligne
