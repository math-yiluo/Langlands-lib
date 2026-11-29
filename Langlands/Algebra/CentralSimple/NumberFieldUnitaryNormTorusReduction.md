# Locally embeddable unitary tori from local and approximation statements

Module: `Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusReduction`.

`Langlands.CentralSimple.NumberFieldUnitaryNormTorusReductionStatement.{u}` is the implication

`NumberFieldUnitaryAlmostAllEmbeddingStatement → NumberFieldUnitaryRegularLocalStatement →
NumberFieldUnitaryLocalRootNeighborhoodStatement → Global.ConjugateReciprocalIrreduciblePlaceStatement →
NumberFieldUnitaryNormTorusStatement`,

and `Langlands.CentralSimple.numberFieldUnitaryNormTorusReduction` proves it. The four
hypotheses are the steps of the proof of Theorem 6.28 of Platonov and Rapinchuk, *Algebraic
Groups and Number Theory* (1994), printed pp. 363–366 (PDF pp. 373–376), source
`platonov-rapinchuk-1994-algebraic-groups-number-theory`: Lemma 6.26 (local embeddings at almost
all places), regular local solutions, the unitary version of Krasner's lemma, and auxiliary
places making `P` a field (here one place, `Langlands.Global.ConjugateReciprocalIrreduciblePlaceStatement`).

## Helper lemmas (namespace `Langlands.CentralSimple.NormTorus`)

* `placeCompletion_nontrivial`: every completion `Global.placeCompletion F v` is nontrivial.
* `one_tmul_injective`: `e ↦ 1 ⊗ e` from `E` to `K ⊗[F] E` is injective for a nontrivial
  commutative `F`-algebra `K` (compare coordinates, `coord_one_tmul`).
* `conjRecip_map`: the image of a conjugate-reciprocal polynomial over `E` in
  `(K ⊗[F] E)[X]` is conjugate-reciprocal for `1 ⊗ z`.

## The proof

Let `F, E, B, τ, z` be as in `NumberFieldUnitaryNormTorusStatement`, `n` the reduced degree of
`B` (`finrank_eq_reducedDegree_mul_self`), so `finrank E B = n²` and `n > 0`, and `b` an
`F`-basis of `E`.

1. Lemma 6.26 gives a finite set `S₀` of places.
2. `NumberFieldUnitaryRegularLocalStatement` gives, at every place `v`, a unitary `x_v` and a
   conjugate-reciprocal `f_v` with `f_v(x_v) = 0`, `f_v'(x_v)` invertible and `1, …, x_v^{n-1}`
   independent. Reading the relation for `f_v` at `i = 0` and `i = n` at one archimedean place
   gives `1 ⊗ 1 = 1 ⊗ ((-1)ⁿ z · conj((-1)ⁿ z))`, hence `z z̄ = 1` (`one_tmul_injective`).
3. `Global.ConjugateReciprocalIrreduciblePlaceStatement` applied to `S₀` gives a place `v₁ ∉ S₀`
   and an open coordinate condition at `v₁`, around a local conjugate-reciprocal polynomial, that
   forces irreducibility.
4. At each `v ∈ S₀`, `NumberFieldUnitaryLocalRootNeighborhoodStatement` applied to `(x_v, f_v)`
   gives an open coordinate condition around `f_v` under which the image of a global
   conjugate-reciprocal `g` (`conjRecip_map`) has a unitary root `y_v` with independent powers.
5. `exists_conjRecip_of_local` (approximation at the places `S₀ ∪ {v₁}`) gives one monic
   conjugate-reciprocal `g ∈ E[X]` of natural degree `n` meeting all these conditions. It is
   irreducible, so `P = AdjoinRoot g` is a field of degree `n` over E.
6. `P` with `involution` (conjugation on `E`, `t ↦ t⁻¹`), the element `t` (`t σ(t) = 1`,
   `Algebra.norm E t = z`, `norm_root`) and `finrank E B = (finrank E P)²` give the global part of
   the conclusion. At `v ∈ S₀` the embedding is `embedding y_v` (injective by
   `embedding_injective`, the identity on `E`, compatible with the involutions by
   `embedding_involution`); at `v ∉ S₀` it is supplied by Lemma 6.26 applied to `(P, σ)`.
