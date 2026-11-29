import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.GroupScheme.Reductive.Basic
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible

/-!
# An irreducible admissible representation of `G(F_v)` occurs in an irreducible unitary
representation of a group in which `G(F_v)` is a direct factor

Let `F` be a number field, `G` a connected reductive group over `F` and `v` a finite place.
Let `π` be a unitary representation of a group `A` on a nonzero complex Hilbert space `E`
without closed invariant subspaces other than `⊥` and `⊤`, and let `incl : G(F_v) →* A` be a
homomorphism such that every element of `A` is `incl y * c` with `c` commuting with the image of
`incl`, and such that the orbits `y ↦ π (incl y) x` are continuous. The proposition
`FinitePlaceFactorOccurrenceStatement` asserts that some irreducible admissible representation
`ρ` of `G(F_v)` has a nonzero equivariant linear map into `E`.

This is the local input of Flath's factorization theorem at a finite place: the restriction of
`π` to `G(F_v)` is a factor representation, `G(F_v)` is a type I group (Getz–Hahn,
Theorem 3.10.2), so the restriction is a multiple of one irreducible unitary representation
(Folland, Theorem 7.17), which is admissible (Getz–Hahn, Theorem 5.3.9) and whose smooth
vectors form an irreducible representation (Getz–Hahn, Proposition 5.3.8). The module contains
no proof.
-/

noncomputable section

universe uF uA uE

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands

/-- **Occurrence of an irreducible admissible representation of `G(F_v)` in an irreducible
unitary representation of a group with `G(F_v)` as a direct factor.**

Data: a number field `F`; an affine group scheme `G` over `F`, locally of finite type, with
`IsConnectedReductive G`; a finite place `v` with `G(F_v)` totally disconnected; a group `A`;
a nonzero complex Hilbert space `E`; a homomorphism `π : A →* (E →L[ℂ] E)` preserving inner
products; a homomorphism `incl : G(F_v) →* A`. Hypotheses: every orbit `y ↦ π (incl y) x` is
continuous; every `a : A` is `incl y * c` for some `y` and some `c` commuting with every `incl y'`;
the only closed subspaces of `E` invariant under every `π a` are `⊥` and `⊤`.

Conclusion: there are a representation `ρ` of `G(F_v)` on a complex vector space `V`, which is
admissible (`Langlands.IsAdmissible`: smooth, with finite-dimensional fixed vectors under every
open subgroup) and irreducible, and a nonzero linear map `j : V → E` with
`j (ρ y x) = π (incl y) (j x)`. -/
def FinitePlaceFactorOccurrenceStatement : Prop :=
  ∀ (F : Type uF) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (v : FinitePlace F) [TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
      (A : Type uA) [Group A]
      (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [Nontrivial E]
      (π : A →* (E →L[ℂ] E)) (incl : PlaceGroupPoints F G (.inr v) →* A),
      (∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y) →
      (∀ x, Continuous fun y => π (incl y) x) →
      (∀ a, ∃ y c, a = incl y * c ∧ ∀ y', incl y' * c = c * incl y') →
      (∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
        (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤) →
      ∃ (V : Type uE) (_ : AddCommGroup V) (_ : Module ℂ V)
        (ρ : Representation ℂ (PlaceGroupPoints F G (.inr v)) V),
        IsAdmissible ρ ∧ ρ.IsIrreducible ∧
          ∃ j : V →ₗ[ℂ] E, j ≠ 0 ∧ ∀ y x, j (ρ y x) = π (incl y) (j x)

end Langlands
