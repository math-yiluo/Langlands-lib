# Compact cyclic vectors in Kronecker tests of star-closed polar groups

Module `Langlands.Group.StarPolarCompactCyclic` (namespace `Langlands.Group.StarPolarCyclic`)
proves that in the Kronecker test representations of a star-closed polar group of complex
matrices, every nonzero invariant subspace contains a vector that is cyclic for the unitary
elements in the following sense.

## The statement

`CyclicClaim S`, for a set `S` of `ι × ι` complex matrices, says: for every `d` and every nonzero
subspace `W` of `EuclideanSpace ℂ (Fin d → ι ⊕ ι)` stable under all `testOp d g` with `g ∈ S`
(`Langlands.Group.StarPolarCyclic.testOp`, the `d`-th Kronecker power of `diag(g, conj g)`),
there is a nonzero `v ∈ W` such that `testOp d g v` lies in the span of the vectors
`testOp d k v`, `k ∈ S` unitary, for every `g ∈ S`.

**Main theorem** `cyclicClaim (S) (hS : IsStarPolar S) : CyclicClaim S`.

## Proof

- `cyclicClaim_of_conj`: the claim for `conjSet U S` (`U` unitary) implies the claim for `S`
  (transport by `testOp d U`).
- `cyclicClaim_of_diagonal` (**diagonal step**): if `S` contains a positive real diagonal matrix
  `D = diag(w)`, the claim for `S ∩ {x | Commute x D}` implies the claim for `S`. Given `W`, take
  its largest word weight `μ` (`exists_top_weight`) and apply the claim for the centralizer to
  the nonzero subspace `W ⊓ weightSpace f μ` (`f` the word weight), which the centralizer preserves
  (`testMatrix_commute_diagonal`, `commute_preserves_weight`); this gives `v`. For `g ∈ S`, write
  `g = k * L * n` with `k` unitary in `S`, `L = leviPart w b` in the centralizer and `n`
  weight-unitriangular (`exists_unitary_mul_upper`, `leviPart_mem`,
  `isWeightUnitriangular_inv_leviPart_mul`). Then `testOp d n v = v`
  (`testMatrix_isWeightUnitriangular`, `unitriangular_fixes_top`), `testOp d L v` lies in the span
  of the unitary translates of `v` inside the centralizer, and applying `testOp d k` keeps it in
  the span of the unitary translates.
- `cyclicClaim_of_central` (**terminal step**): if every positive definite element of `S`
  commutes with all of `S`, the claim holds. Take a nonzero `S`-stable subspace `W' ≤ W` of
  minimal dimension and any nonzero `v ∈ W'`. For `g ∈ S` with polar decomposition `g = p k`
  (`p = g * star k` positive definite), an eigenspace of `testOp d p` in `W'` is `S`-stable since
  `p` is central in `S`, so by minimality `p` acts on `W'` by a scalar, and
  `testOp d g v = c • testOp d k v`.
- `cyclicClaim`: induction on `dim (Matrix ι ι ℂ) - dim (centralizerSpace S)`, where
  `centralizerSpace S` is the commutant of `S` as a complex subspace. If some positive definite
  `p ∈ S` fails to commute with some `s ∈ S`, diagonalize `p = U D U⋆` (spectral theorem), pass
  to `conjSet U S` (which contains `D`, and whose commutant has at least the dimension of the
  commutant of `S`, `finrank_centralizerSpace_le_conj`) and then to the centralizer of `D` in it,
  which is star-closed polar (`IsStarPolar.inter_commute`) and has a strictly larger commutant
  (it contains `D`, which does not commute with `U⋆ s U`). Combine the diagonal step and the
  transport. Otherwise the terminal step applies.

## Provenance

This is derived content: a matrix-group version of step (2) of the proof of Theorem 8.1 in A. W.
Knapp, *Representation theory of semisimple groups: an overview based on examples*, Princeton
Mathematical Series 36 (1986), printed p. 206 (PDF p. 220), registered
`knapp-1986-representation-theory-semisimple-groups`. Knapp takes an Iwasawa decomposition
`G = K A N` and a simultaneous eigenvector `v₀` for `A N` in an irreducible finite-dimensional
representation; `v₀` is cyclic under `K`. The recursion above replaces the Iwasawa decomposition
by one positive diagonal element at a time, and the eigenvector by a vector of largest weight;
it applies to every invariant subspace of the (not necessarily irreducible) test representations.
In `Langlands.Representation.Archimedean.StarPolarIsotypicIdentity` the claim supplies the
`K`-cyclic vectors required by
`Langlands.Archimedean.hasIsotypicPolynomialIdentities_of_tests`.
