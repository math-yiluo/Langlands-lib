# Twisted regular classes and their parameters

This module proves clauses eight to ten of `UnramifiedSimilitudeRegularClassDescription`. Let
`θ` be the cyclic generator of order `d` acting on the upper similitude group, and let `γ` be
a regular semisimple base similitude whose base change has matrix `γ̃`.

- `exists_twistedClassParameter`: every norm `δ` of `γ` has twisted class parameters. Suppose
  `N(δ) = δ θ(δ) ⋯ θ^{d-1}(δ)` is conjugate to `γ̃` by an ambient unit `h`. Then
  `a = h* h`, `b = h⁻¹ δ θ(h)` and `c = μ(δ)` satisfy `IsTwistedClassParameter γ a b c`:
  - `a` is a regular Gram parameter;
  - `b` lies in `M[γ̃]` and its ordered norm is `γ̃`;
  - `b* a b = c θ(a)`;
  - `N(c) = μ(γ)`.

  Moreover `h` presents `δ` (`PresentsTwistedClass δ a b c`).
- `exists_twistedClass`: conversely, parameters with `a = h* h` give the similitude
  `δ = h b θ(h)⁻¹` of multiplier `c`, and `δ` is a norm of `γ`.
- `isTwistedConjugate_iff_isEquivalentTwistedParameter`: two presented norms `δ` and `δ'` are
  twisted conjugate, `δ' = p⁻¹ δ θ(p)`, exactly when their parameters are related by
  `a' = s · t* a t`, `b' = t⁻¹ b θ(t)` and `c' = c s / θ(s)` for a unit `s` of `L` and a unit
  `t` of `M[γ̃]` (`IsEquivalentTwistedParameter`). From `p` one takes `t = h⁻¹ p h'` and
  `s = μ(p)⁻¹`. From `(s, t)` the similitude `h t h'⁻¹` of multiplier `s⁻¹` is a twisted
  conjugator.

## Proof

The algebraic identities live in `TwistedClassAlgebra`:

- `twisted_gram`: the twisted Gram equation `b* a b = c θ(a)`.
- `twisted_similitude`: the similitude equation for `h b θ(h)⁻¹`.
- `inv_inv_mul_map_inv`: the bookkeeping of the multipliers.

These identities use only that `θ` commutes with the adjoint (`ambientAction_adjoint`, from
`adjoint_matrixAction`). The ordered norm of a twisted conjugate is the conjugate of the
ordered norm, because `θ^d = 1` (`orderedNorm_twistedConj_period`). Hence an element whose
ordered norm is the `θ`-fixed matrix `γ̃` (`ambientAction_baseChange`) commutes with it
(`commute_of_orderedNorm_eq`). Similarly, a twisted conjugator between two elements with
ordered norm `γ̃` commutes with `γ̃` (`commute_of_orderedNorm_twistedConj`). By
`inRegularAlgebra_iff`, commuting with `γ̃` is membership in `M[γ̃]`. The multiplier of a
twisted conjugate is computed in `multiplier_twistedConj`.

These are the computations of Labesse, Astérisque 257 (1999), §2.5 (pp. 61–62), for the
twisted group: the norm map on twisted classes and the description of the twisted classes
inside a stable norm class.
