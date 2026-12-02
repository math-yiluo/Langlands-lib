# Completion data extending a prescribed embedding into Laurent series

Module `Langlands.Correspondence.Laumon.PlaceCompletionOfEmbedding`, namespace
`Langlands.Henniart.Laumon`. One theorem, `exists_placeCompletion_of_embedding`.

## Statement

Let `R` be a Dedekind domain with fraction field `K`, `Ω` a separable closure of `K`, `p ≠ 0` an
ideal of `R`, and `Q` a prime of the integral closure `B` of `R` in `Ω` with `Q ∩ R = p`. Let
`κ` be a finite field and `j : K → κ((t))` a ring homomorphism with dense range such that every
`r ∈ R` has `v(j r) ≤ 1`, with `v(j r) < 1` exactly when `r ∈ p` (`v` the `t`-adic valuation of
`κ((t))`). Write `K_Q` for the decomposition field of `Q`, the fixed field in `Ω` of the
stabilizer of `Q` in `Gal(Ω/K)`. Then there are

- a ring homomorphism `ι₀ : K_Q → κ((t))` with dense range,
- a ring homomorphism `ι : Ω → κ((t))^sep` with `ι a = ι₀ a` for `a ∈ K_Q`,
- an isomorphism of topological groups `φ : Gal(κ((t))^sep/κ((t))) ≃ Gal(Ω/K_Q)` with
  `ι (φ(σ) a) = σ (ι a)`,

such that every `b ∈ B` has `w(ι b) ≤ 1`, with `w(ι b) < 1` exactly when `b ∈ Q`, for the
valuation `w = closureValuation` of `κ((t))^sep`, and such that `ι₀` restricted to `K` is `j`.

The first four clauses are the fields of a `PlaceCompletionDatum` (module `EulerPoincare`). The
last clause is what this module adds to the construction in the proof of `placeCompletion`
(module `PlaceCompletionProof`): there the embedding `j` comes from
`exists_laurent_embedding_at_place`, here it is prescribed. In the setting of G. Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), (2.1.1), p. 151, `ι₀` identifies the completion of the henselian trait at
the place with `κ[[t]]`; the theorem makes this identification extend a completion `j` of the
function field fixed in advance.

## Proof

The proof follows that of `placeCompletion`.

1. Make `κ((t))` and `L = κ((t))^sep` into `K`-algebras through `j`. Give `κ((t))` its normed
   field structure (`localNormedField`, complete and ultrametric). The valuation
   `closureValuation` of `L` extends the valuation of `κ((t))`.
2. By the hypothesis on `j`, an element `r` of `R` has valuation `≤ 1` in `L`, and `< 1` exactly
   when `r ∈ p`. `exists_separableClosure_equiv_at_place` (module `PlaceCompletionEmbedding`)
   then gives a `K`-isomorphism `e` of `Ω` with the separable closure of `K` in `L` under which
   the valuation of `L` is `≤ 1` on `B` and `< 1` exactly on `Q`. Let `i : Ω → L` be `e`
   followed by the inclusion.
3. Choose `r ∈ p`, `r ≠ 0`; then `v(i r) < 1`. `exists_place_completion_galois` (module
   `PlaceCompletionDecomposition`), applied to `e`, the density of `j` and this `r`, gives
   `ι₀ : K_Q → κ((t))` with dense range, compatible with `i`, and the isomorphism `φ`
   compatible with `i`.
4. Take `ι = i`. The valuation clause is the property of `e` from step 2. For `a ∈ K`,
   `ι₀ a` and `j a` have the same image in `L`, because `ι` is `K`-linear and `ι a` is the
   image of `ι₀ a`; the map `κ((t)) → L` is injective, so `ι₀ a = j a`.

## Axioms

The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
