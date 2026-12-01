# Truncations of the complete node ring

The module `Langlands.AbelianScheme.NodeRingTruncation` studies the ring
`NodeRing F = F[[u, v]]/(uv)` of `Langlands/AbelianScheme/SemistableCurve.lean`
(the completed local ring of an ordinary double point) for a field `F`. It
compares its truncations with those of the polynomial node ring
`NodePolynomialRing F = F[u, v]/(uv)`. It proves that `NodeRing F` is a
complete local ring with maximal ideal `(u, v)`. It also compares
`k ⊗[K] K[u, v]/(uv)` with `k[u, v]/(uv)` for a field extension `k` of `K`.
These are the facts about `k[[u, v]]/(uv)` used in
`Langlands.AbelianScheme.NodeCompletionBaseChange`.

## Ideals

- `nodePolynomialIdeal F`: the ideal `(u, v)` of `F[u, v]/(uv)`, the image
  of Mathlib's `MvPolynomial.idealOfVars (Fin 2) F`.
- `powerSeriesVarsIdeal F`: the ideal `(u, v)` of `F[[u, v]]`.
- `nodeRingIdeal F`: its image `(u, v)` in `F[[u, v]]/(uv)`.

## Truncation of power series

Mathlib's `MvPowerSeries.truncTotalAlgHom (Fin 2) F n` sends a power series
to the class of its truncation below total degree `n` in
`F[u, v] ⧸ (u, v) ^ n`. Its kernel is `(u, v) ^ n ⊆ F[[u, v]]`:

- `pow_powerSeriesVarsIdeal_le_ker`: the truncation kills `(u, v) ^ n`,
  because the extension of `(u, v)` along it is the image of `(u, v)` in
  `F[u, v] ⧸ (u, v) ^ n`, whose `n`-th power is zero;
- `ker_truncTotalAlgHom_le`: through Mathlib's isomorphism
  `MvPowerSeries.toAdicCompletionAlgEquiv` of `F[[u, v]]` with the
  `(u, v)`-adic completion of `F[u, v]`, a series with zero truncation lies
  in the kernel of an evaluation of that completion, which is the `n`-th
  power of the extended ideal (`QuotientPowEquiv.ker_evalₐ_eq_pow`).

So a power series is congruent to its truncation modulo `(u, v) ^ n`
(`sub_truncTotal_mem`).

## Polynomial and complete node rings

`nodePolynomialToNodeRing F : F[u, v]/(uv) →ₐ[F] F[[u, v]]/(uv)` is induced
by the inclusion of polynomials into power series. It carries `(u, v)` onto
`(u, v)` (`map_nodePolynomialIdeal`). It induces bijections
`F[u, v]/(uv, (u, v) ^ n) → F[[u, v]]/(uv, (u, v) ^ n)`
(`nodePolynomialToNodeRing_bijective`):

- surjectivity: a power series is congruent to its truncation;
- injectivity: if a polynomial `f` equals `r + g · uv` with `r` in
  `(u, v) ^ n ⊆ F[[u, v]]` and `g` a power series, truncation gives
  `f ≡ t · uv` modulo `(u, v) ^ n` in `F[u, v]`, with `t` a truncation of
  `g`.

`nodeQuotientPowEquiv F` is the resulting compatible system of
`Langlands.RingTheory.AdicQuotientSystem`.

## Local ring, maximal ideal, completeness

- `idealOfVars_eq_ker`: `(u, v) ⊆ F[u, v]` is the kernel of the constant
  coefficient, so it is maximal (`isMaximal_idealOfVars`); its image
  `(u, v)` in `F[u, v]/(uv)` is maximal (`isMaximal_nodePolynomialIdeal`),
  and every element of `F[u, v]/(uv)` is congruent to a constant modulo
  `(u, v)` (`algebraMap_nodePolynomial_surjective`).
- `uv` lies in `(u, v)`, which lies in the kernel of the constant coefficient
  of `F[[u, v]]`, so `(uv)` is proper (`span_node_ne_top`). Hence
  `F[[u, v]]/(uv)` is nontrivial and, as a quotient of the local ring
  `F[[u, v]]`, local.
- The isomorphism of the first truncations (`nodeResidueEquiv`) shows that
  `(u, v) ⊆ F[[u, v]]/(uv)` is maximal, so it is the maximal ideal
  (`maximalIdeal_nodeRing`).
- `isAdicComplete_nodeRing`: `F[[u, v]]/(uv)` is complete for its maximal
  ideal. It is Hausdorff because it is a noetherian local ring (Mathlib's
  instance for finite modules over noetherian local rings, from the Krull
  intersection theorem). It is precomplete because the completion functor
  preserves the surjection from the complete ring `F[[u, v]]`
  (`AdicCompletion.map_surjective`, `isPrecomplete_nodeRing`).

`nodeMaximalQuotientPowEquiv F` is the system of `(u, v) ⊆ F[u, v]/(uv)`
and the maximal ideal of `F[[u, v]]/(uv)`.

## Extension of the base field

For a field extension `k` of `K`, `nodePolynomialTensorEquiv K k` is the
`k`-algebra isomorphism `k ⊗[K] K[u, v]/(uv) ≃ₐ[k] k[u, v]/(uv)` sending
`c ⊗ u` and `c ⊗ v` to `c u` and `c v`. Its inverse sends `u` and `v` to
`1 ⊗ u` and `1 ⊗ v` (`nodePolynomialToTensor`). It carries the extension of
`(u, v)` onto `(u, v)`, which gives the system
`nodePolynomialTensorQuotientPowEquiv K k`.
