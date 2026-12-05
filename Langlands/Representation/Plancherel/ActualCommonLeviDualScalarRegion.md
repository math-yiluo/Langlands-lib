# A common scalar region for the two dual operators of a normalized comparison

This module supplies the scalarity hypothesis of
`DynamicCommonLeviPairPoleData.exists_pairPoleData` for the smooth dual of
the inducing representation of the common-Levi comparison of Waldspurger, *La
formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
V.3, printed p. 295 (`waldspurger-2003-plancherel`). In VI.4.1(ii), printed
pp. 312–313, the second operator acts on this smooth dual at the inverse
parameter.

The setting is that of `ActualCommonLeviRationalTensor`. Here `p` is a
continued pair of the compact integral from `P(ψ)` to `P(ψ')` on `A`, and `q`
is a continued pair of the integral back on the smooth dual `Ǎ`. The
Library's `ScalarInverseData` for `p`, `q` contains a third continued pair,
`forwardDual`, of the forward integral on `Ǎ`. It states that on the generic
locus, at the inverse parameter, the two round trips of `forwardDual` and `q`
are the scalar `scalarNumerator / scalarDenominator`.

- `continuedPair_eq_fullDomain`: a continuation on an open convergence region
  (`ContinuedPair`) and a continuation on the full convergence domain of the
  same compact integral have the same value wherever both are regular. This is
  `rationalOperatorContinuationData_natural` with identity maps.
- `exists_dualScalarRegion`: let `O` be a nonempty open subset of the generic
  locus. Let `p₁`, `p₂` be full-domain continuations on `Ǎ` of the forward
  integral (with the squared-modulus datum of `forwardDual`) and of the reverse
  integral (with that of `q`). Then there is a nonempty open set `E` of
  parameters `y` with `y⁻¹ ∈ O` on which `p₁` and `p₂` are regular, and for
  each `y ∈ E` both `p₂(y) ∘ p₁(y)` and `p₁(y) ∘ p₂(y)` equal one scalar `c`.

Proof of the second result. `E` is the intersection of the inverse image of
`O` with the regular regions of `p₁` and `p₂`. These regions are dense and
open, since the denominators are nonzero regular functions: each one does
not vanish on its domain, which is nonempty by hypothesis
(`rationalUnramifiedRegular_dense_nonzero`). So `E` is open and nonempty. For
`y ∈ E`, put `z = y⁻¹`, a point of the generic locus with `z⁻¹ = y`. There
`forwardDual` and `q` are regular, with values those of `p₁` and `p₂` by the
first result. The fields `reverse_forward` and `forward_reverse` of the scalar
inverse data give both round trips with the scalar
`scalarNumerator(z) / scalarDenominator(z)`.
