# Recovery of an admissible compact-finite module from its closure

`Langlands.Archimedean.CompactFiniteClosureRecoveryStatement` is a statement about two
compact groups acting on one Hilbert space.

## Setting

- `K` and `U` are compact, second-countable topological groups.
- `E` is a complex Hilbert space.
- `π : K →* (E →L[ℂ] E)` and `ρ : U →* (E →L[ℂ] E)` act by isometries. Every orbit map
  `k ↦ π k x` and `u ↦ ρ u x` is continuous, and the two actions commute:
  `π k (ρ u x) = ρ u (π k x)`.
- `M` is a complex subspace of `E`, not assumed closed, stable under both actions.
- Every vector of `M` is `K`-finite: its `π`-orbit spans a finite-dimensional
  subspace (`FiniteVectors.IsFiniteVector (linearRepresentation π)`).
- Every vector of `M` is fixed by `ρ` on some open subgroup of `U`.
- Admissibility at the fixed level: for every continuous homomorphism
  `τ : K →* Matrix (Fin d) (Fin d) ℂ`, there is a finite-dimensional subspace `A` of
  `Fin d → E` containing every tuple `y` with all `y i ∈ M`, all `y i` fixed by every
  `ρ u`, and `π k (y i) = ∑ j, τ k j i • y j` for all `k` and `i`. Such a tuple lists
  the images of the standard basis under a `K`-equivariant linear map from `ℂ^d`, with
  `K` acting through `τ`, to the `U`-fixed vectors of `M`.

## Conclusion

Every vector `x` in the closure of `M` that is fixed by all of `U` and is `K`-finite
belongs to `M`.

## Provenance

This is an internal statement derived from the compact-finite recovery theorems of
the Library; it has no counterpart stated in this form in the literature. With `U`
trivial it is the recovery of compact-finite vectors from the closure of an
admissible compact-finite subspace, which the Library proves as
`Langlands.Archimedean.admissibleCompactFiniteClosure` and, for a dense equivariant
image, as part of `Langlands.Archimedean.compactHilbertAdmissibility`. The second group
`U` models a compact open subgroup of the finite adelic points of a reductive group,
acting by right translation and commuting with the archimedean maximal compact
subgroup `K`. Averaging over `U` brings fixed vectors of the closure into the closure
of the `U`-fixed vectors of `M`. Admissibility is then needed only for the `U`-fixed
vectors, which is the finiteness at a compact open level that Getz and Hahn, *An
Introduction to Automorphic Representations* (2024), prove for irreducible unitary
adelic representations in Theorem 6.6.2 and (6.25), printed pp. 170–171 (PDF
pp. 184–185).

The statement is the closure step for comparisons between closed invariant subspaces
of an admissible Hilbert representation and their compact-finite vectors, as in
Getz–Hahn, Theorems 4.4.9 and 4.4.10, printed p. 119 (PDF p. 134): an admissible
Hilbert representation is irreducible exactly when its `(𝔤, K)`-module is, and
infinitesimally equivalent irreducible unitary representations are unitarily
equivalent. Getz and Hahn quote these from Wallach, *Real Reductive Groups I*,
Theorems 3.4.11 and 3.4.12.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
