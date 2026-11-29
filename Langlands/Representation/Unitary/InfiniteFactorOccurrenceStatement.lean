import Langlands.Global.AdelicGroupPoints
import Langlands.Global.AdelicGroupProduct
import Langlands.GroupScheme.Reductive.Basic
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement

/-!
# An irreducible unitary representation of `G(F_∞)` occurs in an irreducible unitary
representation of a group that is the product of the image of `G(F_∞)` and its centralizer

Let `F` be a number field, `G` a connected reductive group over `F` and
`G(F_∞) = InfiniteAdelicGroupPoints F G` the product of the points of `G` over the archimedean
completions. Let `π` be a unitary representation of a group `A` on a nonzero complex Hilbert
space `E` without closed invariant subspaces other than `⊥` and `⊤`, and let
`incl : G(F_∞) →* A` be a homomorphism such that every element of `A` is `incl g * c` with `c`
commuting with the image of `incl`, and such that the orbits `g ↦ π (incl g) x` are continuous. The
proposition `InfiniteFactorOccurrenceStatement` asserts that `E` contains a nonzero closed
`G(F_∞)`-invariant subspace without closed `G(F_∞)`-invariant subspaces other than `⊥` and
itself (`Langlands.Analysis.IsIrreducibleInvariantSubspace (π.comp incl)`).

This is the archimedean input of Flath's factorization theorem: the restriction of `π` to
`G(F_∞)` is a factor representation, `G(F_∞)` is a type I group (Getz–Hahn, Theorem 3.10.2),
so the restriction is a multiple of one irreducible unitary representation (Folland,
Theorem 7.17). The module contains no proof.
-/

noncomputable section

universe uF uA uE

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands

/-- **Occurrence of an irreducible unitary representation of `G(F_∞)` in an irreducible
unitary representation of a group that is the product of the image of `G(F_∞)` and its
centralizer.**

Data: a number field `F`; an affine group scheme `G` over `F`, locally of finite type, with
`IsConnectedReductive G`; a group `A`; a nonzero complex Hilbert space `E`; a homomorphism
`π : A →* (E →L[ℂ] E)` preserving inner products; a homomorphism
`incl : InfiniteAdelicGroupPoints F G →* A`. Hypotheses: every orbit `g ↦ π (incl g) x` is
continuous; every `a : A` is `incl g * c` for some `g` and some `c` commuting with every `incl g'`;
the only closed subspaces of `E` invariant under every `π a` are `⊥` and `⊤`.

Conclusion: there is a subspace `W` of `E` with
`Langlands.Analysis.IsIrreducibleInvariantSubspace (π.comp incl) W`: `W ≠ ⊥`, `W` is closed and
invariant under every `π (incl g)`, and its only closed subspaces invariant under every
`π (incl g)` are `⊥` and `W`. -/
def InfiniteFactorOccurrenceStatement : Prop :=
  ∀ (F : Type uF) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (A : Type uA) [Group A]
      (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [Nontrivial E]
      (π : A →* (E →L[ℂ] E)) (incl : InfiniteAdelicGroupPoints F G →* A),
      (∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y) →
      (∀ x, Continuous fun g => π (incl g) x) →
      (∀ a, ∃ g c, a = incl g * c ∧ ∀ g', incl g' * c = c * incl g') →
      (∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
        (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤) →
      ∃ W : Submodule ℂ E, Langlands.Analysis.IsIrreducibleInvariantSubspace (π.comp incl) W

end Langlands
