import Langlands.Global.AdelicGroupPoints
import Langlands.Global.AdelicGroupProduct
import Langlands.GroupScheme.Reductive.Basic
import Langlands.Representation.Unitary.PrimaryRepresentation

/-!
# Primary unitary representations of `G(F_∞)` contain irreducible ones

Let `F` be a number field, `G` a connected reductive group over `F` and
`G(F_∞) = InfiniteAdelicGroupPoints F G` the group of points of `G` over the product of the
archimedean completions of `F`, with the Library's topology of evaluation of regular functions.
The proposition `InfiniteAdelicPrimaryOccurrenceStatement` asserts that every strongly
continuous primary unitary representation of `G(F_∞)` on a nonzero complex Hilbert space has a
nonzero closed invariant subspace without closed invariant subspaces other than `⊥` and itself
(`Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace`).

This is a consequence of the type I property of `G(F_∞)`, the group of real points of the
affine algebraic group `Res_{F/ℚ} G` over `ℝ` (Getz–Hahn, Theorem 3.10.2; Harish-Chandra for
reductive groups). The module contains no proof.
-/

noncomputable section

universe uF uE

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands

/-- **Primary unitary representations of `G(F_∞)` contain irreducible unitary
representations.**

Data: a number field `F`; an affine group scheme `G` over `F`, locally of finite type, with
`IsConnectedReductive G`. Conclusion: `G(F_∞) = InfiniteAdelicGroupPoints F G` has the
property `Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace` for Hilbert spaces
in `Type uE`: for every nonzero complex Hilbert space `E : Type uE` and every representation
`ρ : G(F_∞) →* (E →L[ℂ] E)` preserving inner products, with continuous orbit maps
`g ↦ ρ g x`, and primary (every bounded operator in the center of its commutant is a scalar),
some subspace `W` of `E` is nonzero, closed, invariant under every `ρ g`, and has no closed
subspaces invariant under every `ρ g` other than `⊥` and `W`. -/
def InfiniteAdelicPrimaryOccurrenceStatement : Prop :=
  ∀ (F : Type uF) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{uE}
      (InfiniteAdelicGroupPoints F G)

end Langlands
