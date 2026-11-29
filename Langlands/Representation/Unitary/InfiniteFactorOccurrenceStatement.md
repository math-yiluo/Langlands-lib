# Occurrence of an irreducible unitary representation of `G(F_∞)` in an irreducible unitary representation (statement)

Module `Langlands.Representation.Unitary.InfiniteFactorOccurrenceStatement` contains one
proposition definition and no proof:

- `Langlands.InfiniteFactorOccurrenceStatement`.

Let `G` be a connected reductive group over a number field `F` and `G(F_∞)` the group of points
of `G` over `F ⊗_ℚ ℝ`. Let `π` be an irreducible unitary representation of a group `A` that is
the product of the image of a homomorphism from `G(F_∞)` and the centralizer of that image:
every element of `A` is a product of an element of the image and an element commuting with the
image. The statement says that the restriction of
`π` to `G(F_∞)` contains an irreducible unitary representation of `G(F_∞)`, realized as a closed
invariant subspace. This is the archimedean input of Flath's factorization of irreducible
unitary representations of `G(𝔸_F)`.

## Setting and notation from the Library

- `F` is a number field and `G : GroupScheme (Spec (CommRingCat.of F))` is affine
  (`IsAffine G.X.left`) and locally of finite type, with `IsConnectedReductive G` (module
  `Langlands.GroupScheme.Reductive.Basic`).
- `G(F_∞) = InfiniteAdelicGroupPoints F G` (module `Langlands.Global.AdelicGroupPoints`) is the
  group of points of `G` over `InfiniteAdeleRing F`, the product of the archimedean completions
  of `F`. Its topology is the topology of evaluation of regular functions
  (`InfiniteAdelicGroupPoints.topologicalSpace`, module
  `Langlands.Global.AdelicGroupPointTopology`), for which it is a Hausdorff topological group.

## Statement

**Data.** A number field `F : Type uF`; `G` as above with `IsConnectedReductive G`; a group
`A : Type uA`; a nonzero complex Hilbert space `E : Type uE`; a monoid homomorphism
`π : A →* (E →L[ℂ] E)`; a monoid homomorphism `incl : G(F_∞) →* A`.

**Hypotheses.**

1. `⟪π a x, π a y⟫ = ⟪x, y⟫` for all `a`, `x`, `y`.
2. For every `x ∈ E`, the orbit map `g ↦ π (incl g) x` on `G(F_∞)` is continuous.
3. Every `a : A` can be written `a = incl g * c` with `g ∈ G(F_∞)` and `c` commuting with every
   `incl g'`.
4. Every closed subspace `Q` of `E` with `π a Q ⊆ Q` for all `a` is `⊥` or `⊤`.

**Conclusion.** There is a subspace `W` of `E` with
`Langlands.Analysis.IsIrreducibleInvariantSubspace (π.comp incl) W` (module
`Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement`): `W ≠ ⊥`, `W` is closed
and invariant under every `π (incl g)`, and every closed subspace `Q ≤ W` invariant under every
`π (incl g)` is `⊥` or `W`.

## Remarks on the formalization

- Since `π` is a monoid homomorphism, every `π a` is invertible with inverse `π a⁻¹`. With
  hypothesis 1, every `π a` is unitary. No topology on `A` is used; only the restriction to
  `G(F_∞)` is required to be strongly continuous (hypothesis 2).
- Hypothesis 3 holds for `A = G(𝔸_F)` and `incl` the homomorphism underlying
  `ofInfinite F G` (module `Langlands.Global.AdelicGroupProduct`): a point `g` is the product of `ofInfinite (g_∞)` and
  its finite part, which commutes with the image of `ofInfinite`. It holds in the same way for
  any group of the form `G(F_∞) × B`.
- The conclusion gives the irreducible representation as a subspace of `E`: the action of
  `G(F_∞)` on `W` by the restrictions of the `π (incl g)` is a strongly continuous, topologically
  irreducible unitary representation.

## Why the statement is true

The argument is the proof of Folland, Theorem 7.17, with `G(F_∞)` in place of the first factor
of a product.

1. **Schur's lemma.** The set `π(A)` of unitary operators is closed under adjoints
   (`π(a)* = π(a⁻¹)`) and has no closed invariant subspaces other than `⊥` and `⊤`. By Schur's
   lemma (Folland, Theorem 3.5), every bounded operator commuting with every `π a` is a scalar.
2. **The restriction is primary.** Put `π₁ = π ∘ incl`, a strongly continuous unitary
   representation of `G(F_∞)`. An operator `T` in the center of the commutant of `π₁` commutes
   with every `π c` for `c` commuting with the image of `incl`, hence with every `π a` by
   hypothesis 3, and is a scalar by step 1. So `π₁` is primary.
3. **Type I.** `G(F_∞) = (Res_{F/ℚ} G)(ℝ)` is the group of real points of an affine algebraic
   group over `ℝ`, a local field of characteristic zero, so it is a type I group (Getz–Hahn,
   Theorem 3.10.2). By the definition of type I groups (Folland, §7.2), `π₁` is a direct sum of
   copies of one irreducible unitary representation; that definition concerns all primary
   representations, with no condition on the dimension of the Hilbert space. One copy is a closed subspace `W` with the
   stated properties.

## Use and provenance

This is derived content, formulated for the Library. It combines the type I property of
`G(F_∞)` with Folland's argument that the restriction of an irreducible representation of a
product to a type I factor is a multiple of an irreducible representation. The following are
derived and not in the sources in this form:

- the product `G(F_∞) × B` is replaced by a group `A` with a homomorphism from `G(F_∞)` such
  that `A` is the product of the image and its centralizer (hypothesis 3); the image need not
  have a complement;
- the irreducible representation is given as a closed invariant subspace of `E`.

It is the archimedean input for factoring an irreducible closed invariant subspace of
`L²([G])` as a restricted tensor product (Library statement
`Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement`).

Sources:

- J. R. Getz and H. Hahn, *An introduction to automorphic representations, with a view toward
  trace formulae*, GTM 300 (2024), registered `getz-hahn-2024-automorphic-representations`.
  - Theorem 3.10.2 (printed p. 97, PDF p. 113): if `G` is an affine algebraic group over a
    characteristic zero local field `F`, then `G(F)` is of type I.
- G. B. Folland, *A course in abstract harmonic analysis*, 2nd ed. (2015), registered
  `folland-2015-abstract-harmonic-analysis-second`.
  - Theorem 3.5, Schur's lemma (printed p. 77, PDF p. 90).
  - §7.2 (printed p. 229, PDF p. 242): primary representations and the definition of type I
    groups (every primary representation is a direct sum of copies of one irreducible
    representation).
  - Theorem 7.17 and its proof (printed p. 237, PDF p. 250): if `G₁` is type I, every
    irreducible representation of `G₁ × G₂` is an outer tensor product; the proof shows that the
    restriction to `G₁` is primary.
