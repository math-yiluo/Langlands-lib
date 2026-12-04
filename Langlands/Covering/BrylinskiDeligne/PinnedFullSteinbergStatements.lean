import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection
import Langlands.Covering.BrylinskiDeligne.QuadraticForm
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.GroupTheory.UniversalCentralExtension
import Langlands.KTheory.MilnorK2
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Presentation, universality and kernel symbol of the full pinned Steinberg group

Three statements about the projection from the full Steinberg group, with relations (A), (B)
and (B′) together, to the rational points of a split simply connected group with a pinning.
The root system may be reducible and may have components of rank one.

* `PinnedFullSteinbergPresentationStatement`: over every field, the full torus-defect quotient
  maps bijectively onto the rational points (Steinberg, *Lectures on Chevalley Groups*,
  Chapter 6, Theorem 8).
* `PinnedFullSteinbergUniversalStatement`: over an infinite field, or a finite field with more
  than four elements which does not have nine elements when some simple root is orthogonal to
  all other simple roots, the projection is a universal central extension (Steinberg,
  Chapter 7, Theorem 10, for each irreducible component).
* `PinnedFullSteinbergKernelSymbolStatement`: over every field, for every Weyl-invariant
  integral quadratic form `Q` on the cocharacters, some homomorphism from the kernel of the
  projection to Milnor `K₂` sends the torus defect of every root `α` at `a, b` to
  `{a, b} ^ Q(α^∨)` (Matsumoto 1969, Corollary 5.11, with Brylinski–Deligne (11.1.4)–(11.1.5)).
-/

universe w u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

/-- For a split simply connected group with a pinning over any field and every Chevalley model
of the pinned root datum, the full torus-defect quotient maps bijectively onto the rational
points. -/
def PinnedFullSteinbergPresentationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k),
      Function.Bijective (pinnedFullTorusDefectProjection p M)

/-- For a split simply connected group with a pinning, over an infinite field or a finite field
with more than four elements which, when some simple root is orthogonal to all other simple
roots, does not have nine elements, the projection from the full Steinberg group to the rational
points is a universal central extension among extensions with middle group in `Type w`, for
every Chevalley model of the pinned root datum. -/
def PinnedFullSteinbergUniversalStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G →
    (Infinite k ∨ (4 < Nat.card k ∧ (Nat.card k ≠ 9 ∨
      ∀ a ∈ p.base.support, ∃ b ∈ p.base.support, b ≠ a ∧ p.rootDatum.pairing a b ≠ 0))) →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k),
      IsUniversalCentralExtension.{w} (pinnedFullSteinbergProjection p M)

/-- For a split simply connected group with a pinning over any field, every Chevalley model of
the pinned root datum and every Weyl-invariant integral quadratic form `Q` on the cocharacters
of the pinned torus, some homomorphism from the kernel of the projection from the full Steinberg
group to Milnor `K₂` sends the torus defect of every root `α` at units `a, b` to
`{a, b} ^ Q(α^∨)`. -/
def PinnedFullSteinbergKernelSymbolStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)
      (Q : WeylInvariantQuadraticForm p),
      ∃ φ : (pinnedFullSteinbergProjection p M).ker →* MilnorK2 k,
        ∀ (α : p.rootIndex) (a b : kˣ),
          φ ⟨FullSteinbergGroup.torusDefect _ α a b,
              (pinnedFullSteinbergProjection p M).mem_ker.2
                (pinnedFullSteinbergProjection_torusDefect p M α a b)⟩ =
            MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α)

end Langlands.Covering.BrylinskiDeligne
