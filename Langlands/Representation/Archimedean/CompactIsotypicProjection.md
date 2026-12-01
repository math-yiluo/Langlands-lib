# The isotypic projection of a compact group as an average

Module `Langlands.Representation.Archimedean.CompactIsotypicProjection` (namespace
`Langlands.Archimedean`) proves that, for a compact group `K` with an invariant probability measure
`ν` and a continuous irreducible unitary matrix representation `τ` of dimension `d`, the operator
`x ↦ ∫ d · conj (tr τ(k)) • π(k) x dν(k)` is the orthogonal projection onto the `τ`-isotypic
subspace of a unitary representation `π`.

## Statements

Throughout, irreducibility of `τ : K →* Matrix (Fin d) (Fin d) ℂ` is the hypothesis that every
subspace of `Fin d → ℂ` stable under all `τ k` is `⊥` or `⊤`, and unitarity is
`τ k ∈ unitaryGroup (Fin d) ℂ` for all `k`.

- `exists_eq_smul_one_of_commute` (**Schur's lemma**): a matrix commuting with every `τ k` of an
  irreducible `τ` is a scalar multiple of `1`.
- `map_inv_eq_star`: for unitary `τ`, `τ k⁻¹ = star (τ k)`.
- `isotypicWeight τ hτc : C(K, ℂ)` is the continuous function `k ↦ d · conj (tr τ(k))`;
  `isotypicWeight_inv` records `isotypicWeight k = conj (isotypicWeight k⁻¹)` for unitary `τ`.
- `integral_isotypicWeight_mul_apply` (**orthogonality**): for `K` a compact topological group
  with a left-invariant Borel probability measure `ν`, and `τ` continuous, unitary and
  irreducible, `∫ d · conj (tr τ(k)) · τ(k)_{ab} dν(k) = δ_{ab}`.
- `compactAverage_isotypicWeight` (**main theorem**): let `π : G →* (E →L[ℂ] E)` be a
  representation of a topological group `G` on a complex Hilbert space, `K` a compact second
  countable subgroup with jointly continuous action `(k, x) ↦ π k x` (`hπ`), `π k` preserving
  inner products for `k ∈ K`, and `ν` a left- and inversion-invariant Borel probability measure
  on `K`. Then the Library's compact average
  `Langlands.Archimedean.compactAverage ν hπ (isotypicWeight τ hτc)` equals
  `(Langlands.Analysis.isotypicSubspace π K d τ).starProjection`. Here `isotypicSubspace` is the
  closure of the sum of the ranges of all `K`-intertwiners `(Fin d → ℂ) →ₗ[ℂ] E` from `τ`
  (`Langlands.Archimedean.intertwiners`).

## Proof

- Schur's lemma: an eigenspace of the matrix is `τ`-stable, nonzero, hence everything.
- Orthogonality: the average `B(A) = ∫ τ(k) A τ(k)⋆ dν(k)` (entrywise integral) commutes with every
  `τ h` by left invariance of `ν`, so it is `c • 1` by Schur's lemma, with `c = tr A / d` by
  comparing traces. Applied to the matrix unit `A = single b i 1` and summed over `i`, this gives
  the orthogonality relation.
- Main theorem: write `Q` for the average. `Q` is self-adjoint by the Library's
  `adjoint_compactAverage`, because `isotypicWeight_inv` holds and `ν` is inversion invariant.
  For an intertwiner `T`, `Q (T e) = T (M e)` with
  `M_{ab} = ∫ d · conj (tr τ(k)) · τ(k)_{ab} dν(k)`, so orthogonality gives `M = 1` and `Q` fixes the
  range of `T`. For any `x`, the vectors `u j i = ∫ d · conj τ(k)_{ji} • π(k) x dν(k)` give
  intertwiners `T_i e = Σ_j e_j • u j i` (left invariance of `ν`), and `Q x = Σ_i T_i (e_i)`, so `Q x`
  lies in the isotypic subspace. Since `Q` fixes a dense subspace of the isotypic subspace and is
  self-adjoint, `x - Q x` is orthogonal to the isotypic subspace, and
  `Submodule.eq_starProjection_of_mem_of_inner_eq_zero` identifies `Q x` with the orthogonal
  projection of `x`.

## Provenance

This is part (e) of the Peter–Weyl theorem in A. W. Knapp, *Representation theory of semisimple
groups: an overview based on examples*, Princeton Mathematical Series 36 (1986), Theorem 1.12(e),
printed p. 17 (PDF p. 31), registered `knapp-1986-representation-theory-semisimple-groups`: the
orthogonal projection `E_τ` onto the closure of the sum of the irreducible invariant subspaces
equivalent to `τ` is `d_τ Φ(conj χ_τ)`. Knapp proves (e) on printed p. 20 (PDF p. 34) for a
representation of the compact group itself: `E'_τ = d_τ Φ(conj χ_τ)` is a self-adjoint idempotent by
convolution identities of characters, it is the identity on every irreducible subspace of type `τ`
by Schur orthogonality, and it vanishes on the other types, using the decomposition of the space
into irreducibles (part (d)). The Lean proof needs neither the convolution identities nor
part (d): it shows directly that the range lies in the isotypic subspace and that the operator is
self-adjoint and fixes the isotypic subspace. The orthogonality relation it needs is derived
from Schur's lemma by the averaging argument above.
