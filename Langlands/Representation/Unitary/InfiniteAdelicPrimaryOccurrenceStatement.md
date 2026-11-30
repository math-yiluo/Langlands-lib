# Primary unitary representations of `G(F_∞)` contain irreducible ones (statement)

Module `Langlands.Representation.Unitary.InfiniteAdelicPrimaryOccurrenceStatement` contains one
proposition definition and no proof:

- `Langlands.InfiniteAdelicPrimaryOccurrenceStatement`.

Let `G` be a connected reductive group over a number field `F` and `G(F_∞)` the group of points
of `G` over `F ⊗_ℚ ℝ`, the product of the archimedean completions of `F`. The statement says
that every primary (factor) unitary representation of `G(F_∞)` on a nonzero Hilbert space
contains an irreducible unitary representation, realized as a closed invariant subspace. This
is the consequence of the type I property of `G(F_∞)` that is used to find irreducible
representations of `G(F_∞)` inside primary ones.

## Setting and notation from the Library

- `F` is a number field and `G : GroupScheme (Spec (CommRingCat.of F))` is affine
  (`IsAffine G.X.left`) and locally of finite type, with `IsConnectedReductive G` (module
  `Langlands.GroupScheme.Reductive.Basic`).
- `G(F_∞) = InfiniteAdelicGroupPoints F G` (module `Langlands.Global.AdelicGroupPoints`) is the
  group of points of `G` over `InfiniteAdeleRing F`. Its topology is the topology of evaluation
  of regular functions (`InfiniteAdelicGroupPoints.topologicalSpace`, module
  `Langlands.Global.AdelicGroupPointTopology`), for which it is a Hausdorff topological group.
- `Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace` and
  `Langlands.Analysis.IsPrimaryRepresentation` are defined in module
  `Langlands.Representation.Unitary.PrimaryRepresentation`.

## Statement

**Data.** A number field `F : Type uF`; `G` as above with `IsConnectedReductive G`.

**Conclusion.** `PrimaryRepresentationsHaveIrreducibleSubspace.{uE} (InfiniteAdelicGroupPoints F G)`.
Unfolded: for every nonzero complex Hilbert space `E : Type uE` and every monoid homomorphism
`ρ : G(F_∞) →* (E →L[ℂ] E)` such that

1. `⟪ρ g x, ρ g y⟫ = ⟪x, y⟫` for all `g`, `x`, `y`;
2. for every `x ∈ E`, the orbit map `g ↦ ρ g x` on `G(F_∞)` is continuous;
3. `ρ` is primary: every bounded operator `T` commuting with every `ρ g` and with every bounded
   operator that commutes with every `ρ g` is a scalar multiple of the identity,

there is a subspace `W` of `E` with `Langlands.Analysis.IsIrreducibleInvariantSubspace ρ W`:
`W ≠ ⊥`, `W` is closed and invariant under every `ρ g`, and every closed subspace `Q ≤ W`
invariant under every `ρ g` is `⊥` or `W`.

## Remarks on the formalization

- Conditions 1 and 2 say that `ρ` is a unitary representation of the topological group
  `G(F_∞)`: each `ρ g` is invertible with inverse `ρ g⁻¹`, hence unitary.
- No separability condition is imposed on `E`; the universe `uE` of the Hilbert spaces is a
  parameter of the statement.
- The action of `G(F_∞)` on `W` by the restrictions of the `ρ g` is a strongly continuous,
  topologically irreducible unitary representation.

## Why the statement is true

1. **`G(F_∞)` is type I.** `F ⊗_ℚ ℝ` is the product of the archimedean completions of `F`, so
   `G(F_∞) = G(F ⊗_ℚ ℝ)` is the group `(Res_{F/ℚ} G)(ℝ)` of real points of the Weil restriction
   of `G`, an affine algebraic group over `ℝ`, with its usual topology. By Getz–Hahn, Theorem
   3.10.2, the points of an affine algebraic group over a local field of characteristic zero
   form a type I group. Over `ℝ` this rests on Harish-Chandra's theorem that connected
   semisimple Lie groups are CCR, CCR groups being type I (Folland, Theorems 7.7 and 7.8(a)),
   and on Dixmier's theorem that connected real algebraic groups are type I (Folland, Theorem
   7.8(c)); `G(F_∞)` itself need not be connected or semisimple, and Getz–Hahn's theorem covers
   the full group of points.
2. **From type I to an irreducible subspace.** By the definition of type I groups (Folland,
   §7.2), the primary representation `ρ` is a direct sum of copies of one irreducible unitary
   representation; that definition concerns all primary representations, with no condition on
   the dimension of the Hilbert space. As `E ≠ 0` the sum is nonempty, and one summand is a
   closed subspace `W` with the stated properties.

## Use and provenance

This is derived content, formulated for the Library: the type I property of `G(F_∞)` (Getz–Hahn,
Theorem 3.10.2) combined with Folland's definition of type I groups, in the weaker form that
every primary unitary representation contains an irreducible closed invariant subspace. The
statement concerns connected reductive groups only, although the cited theorem applies to every
affine algebraic group.

It is the input needed for `Langlands.InfiniteFactorOccurrenceStatement` (module
`Langlands.Representation.Unitary.InfiniteFactorOccurrenceStatement`): there the restriction to
`G(F_∞)` of an irreducible unitary representation of a group that is the product of the image
of `G(F_∞)` and its centralizer is primary by Schur's lemma (Folland, proof of Theorem 7.17),
and the present statement gives the irreducible closed invariant subspace.

Sources:

- J. R. Getz and H. Hahn, *An introduction to automorphic representations, with a view toward
  trace formulae*, GTM 300 (2024), registered `getz-hahn-2024-automorphic-representations`.
  - Theorem 3.10.2 (printed p. 97, PDF p. 113): if `G` is an affine algebraic group over a
    characteristic zero local field `F`, then `G(F)` is of type I.
- G. B. Folland, *A course in abstract harmonic analysis*, 2nd ed. (2015), registered
  `folland-2015-abstract-harmonic-analysis-second`.
  - §7.2 (printed p. 229, PDF p. 242): primary representations and the definition of type I
    groups (every primary representation is a direct sum of copies of some irreducible
    representation).
  - Theorems 7.7 and 7.8 (printed pp. 230–231, PDF pp. 243–244): CCR groups are type I;
    connected semisimple Lie groups are CCR (Harish-Chandra); connected real algebraic groups
    are type I (Dixmier).
