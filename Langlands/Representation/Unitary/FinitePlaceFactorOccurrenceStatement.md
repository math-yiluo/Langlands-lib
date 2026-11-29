# Occurrence of an irreducible admissible representation of `G(F_v)` in an irreducible unitary representation (statement)

Module `Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceStatement` contains one
proposition definition and no proof:

- `Langlands.FinitePlaceFactorOccurrenceStatement`.

Let `G` be a connected reductive group over a number field `F` and `v` a finite place. Let `π`
be an irreducible unitary representation of a group `A` in which `G(F_v)` sits as a "direct
factor": every element of `A` is a product of an element of the image of `G(F_v)` and an element
commuting with that image. The statement says that the restriction of `π` to `G(F_v)` contains
an irreducible admissible representation of `G(F_v)`, realized on smooth vectors by a nonzero
equivariant linear map. This is the local input at a finite place of Flath's factorization of
irreducible unitary representations of `G(𝔸_F)`.

## Setting and notation from the Library

- `F` is a number field and `G : GroupScheme (Spec (CommRingCat.of F))` is affine
  (`IsAffine G.X.left`) and locally of finite type, with `IsConnectedReductive G` (module
  `Langlands.GroupScheme.Reductive.Basic`).
- For a finite place `v : Langlands.Global.FinitePlace F`, `G(F_v)` is
  `PlaceGroupPoints F G (.inr v)`, a group by the scoped instances of
  `CategoryTheory.MonObj`, with the Library's topology of local points (module
  `Langlands.Global.AdelicGroupLocalPoints`).
- `Langlands.IsAdmissible ρ` (module `Langlands.Representation.Smooth.Definitions`) says that
  every vector is fixed by an open subgroup and that the fixed vectors
  `Langlands.fixedVectors ρ K` of every open subgroup `K` form a finitely generated (that is,
  finite-dimensional) space. `Representation.IsIrreducible` is Mathlib's algebraic
  irreducibility: the representation is nonzero and has no subrepresentations other than `⊥`
  and `⊤`.

## Statement

**Data.** A number field `F : Type uF`; `G` as above with `IsConnectedReductive G`; a finite
place `v` with `TotallyDisconnectedSpace G(F_v)` (instance binder); a group `A : Type uA`; a
nonzero complex Hilbert space `E : Type uE`; a monoid homomorphism `π : A →* (E →L[ℂ] E)`; a
monoid homomorphism `incl : G(F_v) →* A`.

**Hypotheses.**

1. `⟪π a x, π a y⟫ = ⟪x, y⟫` for all `a`, `x`, `y`.
2. For every `x ∈ E`, the orbit map `y ↦ π (incl y) x` on `G(F_v)` is continuous.
3. Every `a : A` can be written `a = incl y * c` with `y ∈ G(F_v)` and `c` commuting with every
   `incl y'`.
4. Every closed subspace `Q` of `E` with `π a Q ⊆ Q` for all `a` is `⊥` or `⊤`.

**Conclusion.** There are a complex vector space `V : Type uE`, a representation
`ρ : Representation ℂ G(F_v) V` with `IsAdmissible ρ` and `ρ.IsIrreducible`, and a nonzero linear
map `j : V →ₗ[ℂ] E` with `j (ρ y x) = π (incl y) (j x)` for all `y` and `x`.

## Remarks on the formalization

- Since `π` is a monoid homomorphism, every `π a` is invertible with inverse `π a⁻¹`. With
  hypothesis 1, every `π a` is unitary, and `π` is a unitary representation of the discrete
  group `A`. No topology on `A` is used; only the restriction to `G(F_v)` is required to be
  strongly continuous (hypothesis 2).
- Hypothesis 3 holds for `A = G(𝔸_F)` and `incl = ofPlace F G (.inr v)`: a point `g` is the
  product of `ofPlace (g_v)` and the point with `v`-component `1` and the other components of
  `g`, which commutes with the image of `ofPlace`. It holds in the same way for any group of the
  form `G(F_v) × B`.
- The instance binder `TotallyDisconnectedSpace G(F_v)` is true for every finite place: the
  topology of `G(F_v)` is the topology of evaluation of regular functions, so `G(F_v)` is
  homeomorphic to a subspace of a product of copies of the totally disconnected field `F_v`.
- The universe of `V` is the universe of `E`: in the proof `V` is a subspace of `E`.
- Admissibility in the Library's convention asks for finite-dimensional fixed spaces for all
  open subgroups. Every open subgroup of `G(F_v)` contains a compact open subgroup, whose fixed
  space contains the fixed space of the open subgroup, so this is the usual notion.

## Why the statement is true

The argument is the proof of Folland, Theorem 7.17, with `G(F_v)` in place of the first factor
of a product, followed by the admissibility theorem.

1. **Schur's lemma.** The set `π(A)` of unitary operators is closed under adjoints
   (`π(a)* = π(a⁻¹)`), and by hypothesis 4 it has no closed invariant subspaces other than `⊥`
   and `⊤`. By Schur's lemma (Folland, Theorem 3.5, whose proof uses only the spectral theorem
   for the self-adjoint operators commuting with `π(A)`), every bounded operator commuting with
   every `π a` is a scalar.
2. **The restriction is primary.** Put `π₁ = π ∘ incl`, a unitary representation of `G(F_v)`,
   strongly continuous by hypothesis 2. Let `T` be in the center of the commutant of `π₁`. For
   `c` commuting with the image of `incl`, `π c` lies in the commutant of `π₁`, so `T` commutes
   with `π c`. By hypothesis 3, `T` commutes with every `π a`, so `T` is a scalar by step 1.
   Hence `π₁` is primary.
3. **Type I.** `G(F_v)` is the group of `F_v`-points of an affine algebraic group over a local
   field of characteristic zero, so it is a type I group (Getz–Hahn, Theorem 3.10.2). By the
   definition of type I groups (Folland, §7.2), the primary representation `π₁` is a direct sum
   of copies of one irreducible unitary representation `τ` of `G(F_v)` on a Hilbert space
   `H_τ ≠ 0`. (That definition concerns all primary representations, with no condition on the
   dimension of the Hilbert space, so `E` need not be separable.) Fix one copy, a `G(F_v)`-equivariant isometry `ι_τ : H_τ → E`.
4. **Admissibility.** `τ` is admissible (Getz–Hahn, Theorem 5.3.9, Harish-Chandra and
   Bernstein): its space `V = (H_τ)_sm` of smooth vectors is an admissible representation.
   `V` is irreducible because `τ` is (Getz–Hahn, Proposition 5.3.8), and nonzero because it is
   dense (Getz–Hahn, Lemma 5.3.7). Take `ρ` the action of `G(F_v)` on `V` and `j` the
   restriction of `ι_τ` to `V`.

## Use and provenance

This is derived content, formulated for the Library. It combines three results of the sources:
the type I property of `G(F_v)`, Folland's argument that the restriction of an irreducible
representation of a product to a type I factor is a multiple of an irreducible representation,
and the admissibility of irreducible unitary representations. The following are derived and not
in the sources in this form:

- the product `G(F_v) × B` is replaced by a group `A` with a homomorphism from `G(F_v)` whose
  image has a complement commuting with it (hypothesis 3), so that the statement applies to
  `G(𝔸_F)` and to the groups acting on multiplicity spaces;
- the conclusion is stated on smooth vectors, with a linear map into `E`.

It is the finite-place input for factoring an irreducible closed invariant subspace of
`L²([G])` as a restricted tensor product (Library statement
`Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement`).

Sources:

- J. R. Getz and H. Hahn, *An introduction to automorphic representations, with a view toward
  trace formulae*, GTM 300 (2024), registered `getz-hahn-2024-automorphic-representations`.
  - Theorem 3.10.2 (printed p. 97, PDF p. 113): if `G` is an affine algebraic group over a
    characteristic zero local field `F`, then `G(F)` is of type I.
  - Lemma 5.3.7, Proposition 5.3.8 and Theorem 5.3.9 (printed p. 141, PDF p. 156): the smooth
    vectors of a Hilbert space representation are dense; for the points of a reductive group
    over a non-archimedean local field, a unitary representation is irreducible if and only if
    its smooth vectors are, and every irreducible unitary representation is admissible.
- G. B. Folland, *A course in abstract harmonic analysis*, 2nd ed. (2015), registered
  `folland-2015-abstract-harmonic-analysis-second`.
  - Theorem 3.5, Schur's lemma (printed p. 77, PDF p. 90).
  - §7.2 (printed p. 229, PDF p. 242): primary representations and the definition of type I
    groups (every primary representation is a direct sum of copies of one irreducible
    representation).
  - Theorem 7.17 and its proof (printed p. 237, PDF p. 250): if `G₁` is type I, every
    irreducible representation of `G₁ × G₂` is an outer tensor product; the proof shows that the
    restriction to `G₁` is primary.
