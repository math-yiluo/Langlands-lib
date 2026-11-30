# Intrinsic isotypic components of a unitary Hilbert sum

The theorem `unitaryIsotypicHilbertSum` proves
`UnitaryIsotypicHilbertSumStatement` in both universes `uG` and `uE`.

## Finite fibres and the regrouping

The summands are labelled by their classes in the quotient by
`subspaceUnitarySetoid`, unitary equivalence of the restricted actions. Each
fibre of this labelling is finite. For a class, take a representative
summand. Sending each summand of the fibre to itself maps the fibre
injectively into the set of summands unitarily equivalent to the
representative, which is finite by hypothesis.

With these finite fibres, `orthogonalHilbertSumFiniteRegrouping` (module
`Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteRegroupingProof`)
supplies four facts about the
fibre sums: they form an internal Hilbert sum, they are closed, each
orthogonal projection is the finite sum of the projections onto the summands
of the fibre, and each fibre sum is mapped into itself by every linear map
that preserves all original summands. Applied to the operators of the
action, the last fact gives the invariance of the components.

## Nonzero projections between irreducible subspaces

The private lemma `unitarilyEquivalent_of_nonzero_projection` says the
following. Let `Q` and `R` be irreducible closed invariant subspaces. If
the orthogonal projection onto `R`, restricted to `Q`, is nonzero, then `Q`
and `R` are unitarily equivalent. Its proof runs as follows.

1. Let `T : Q → R` be the restricted projection. It intertwines the
   restricted actions (`restrictAction`). The reason is that the projection
   onto a closed invariant subspace commutes with the action
   (`starProjection_commute`).
2. The adjoint of `T` intertwines in the reverse direction
   (`Archimedean.adjoint_mem_boundedIntertwiners`).
3. The operator `T* T` commutes with the action on `Q`. The restricted
   action on `Q` is unitary (`restrictAction_inner`) and topologically
   irreducible (`restrictAction_irreducible`). Schur's lemma for the
   commutant (`Archimedean.exists_eq_scalar_of_unitary_commute`) therefore
   gives a scalar `c` with `T* T = c · id`.
4. The C*-identity `‖T* T‖ = ‖T‖²` gives `‖c‖ = ‖T‖²`. Comparing
   `⟪T x, T x⟫ = c ⟪x, x⟫` then gives `‖T x‖ = ‖T‖ ‖x‖` for every `x`.
5. Since `T` is nonzero, `U = ‖T‖⁻¹ T` is a linear isometry from `Q` to `R`
   that intertwines the actions. Its range is complete, hence closed. The
   range is also invariant and nonzero, because `Q` is nonzero and `U` is
   injective. Irreducibility of `R` makes the range all of `R`, so `U` is a
   surjective isometry intertwining the actions.

## The intrinsic description of a component

Fix a summand `P` with component `C`. Each summand in the fibre of `P` is an
irreducible closed invariant subspace equivalent to `P`. It is therefore one
of the subspaces in the supremum, so `C` lies below that supremum.

For the reverse inclusion, take an irreducible closed invariant subspace `Q`
equivalent to `P` and a vector `x ∈ Q`. Let `y` be `x` minus its projection
onto `C`. Then `y` is orthogonal to every original summand `R`:

* If `R` lies in the fibre of `P`, then `R ≤ C`, and `y` is orthogonal to
  `C`.
* Otherwise the projection onto `R` restricted to `Q` vanishes. If it were
  nonzero, the lemma above would make `Q`, and hence `P`, equivalent to `R`.
  So `x` is orthogonal to `R`. The projection of `x` lies in `C`, which is
  orthogonal to the component of `R` and so to `R`.

The span of the original summands is dense, by the Hilbert-sum hypothesis.
A vector orthogonal to all of them is zero. Hence `x` equals its projection
onto `C` and lies in `C`.

## Original source

The result is the Hilbert-space regrouping in Getz–Hahn,
*An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
Corollary 9.1.3 and (9.5), printed p. 241 (PDF p. 253). There the cuspidal
spectrum is written as the Hilbert direct sum of its isotypic subspaces, each
of finite multiplicity. Both the intrinsic description and the step in the
lemma are used in the proof of Theorem 9.7.3, printed pp. 265–266 (PDF
pp. 277–278). There a nonzero projection of an irreducible subspace onto an
isotypic subspace forces the isomorphism types to agree and puts the
subspace inside that isotypic subspace. The proof of (9.40) also uses the
fact that an isotypic subspace is a finite direct sum of equivalent
irreducible summands. The book does not spell out the argument that a
nonzero projection forces equivalence. The Schur-lemma argument above is the
standard one.
