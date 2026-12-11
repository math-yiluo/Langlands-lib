# Ordinary regular classes and Gram parameters

This module proves clauses five to seven of `UnramifiedSimilitudeRegularClassDescription`.
Let `γ` be a regular semisimple similitude of a model `C`.

- `exists_regularGram`: every `x` stably conjugate to `γ` has a Gram parameter. Write
  `x = h γ h⁻¹` with an ambient unit `h` and `μ(x) = μ(γ)`. Then `a = h* h`
  (`frameGram h`) is a realized self-adjoint unit of `M[γ]` (`IsRegularGram γ a`), and `h`
  presents `x` (`PresentsOrdinaryClass γ x a`).
- `exists_ordinaryClass`: every regular Gram parameter `a = h* h` presents the similitude
  `h γ h⁻¹`, which has multiplier `μ(γ)` and is stably conjugate to `γ`.
- `isConjugate_iff_isEquivalentRegularGram`: let `x` and `x'` have equal multipliers and be
  presented by `a` and `a'`. They are conjugate in the similitude group exactly when
  `a' = s · t* a t` for a scalar `s` and a unit `t` of `M[γ]` (`IsEquivalentRegularGram`).
  - If `p⁻¹ x p = x'`, take `t = h⁻¹ p h'` and `s = μ(p)⁻¹`.
  - Conversely, `h t h'⁻¹` is a similitude of multiplier `s⁻¹` that conjugates `x` to `x'`.

## Proof

The computations take place in the unit group of an algebra with an involution and are
isolated in `OrdinaryClassAlgebra`:

- `units_eq_of_similitude`: the similitude equation `g g* = c` gives `g* = g⁻¹ c`.
- `commute_gram_of_conj`: if `h g h⁻¹` is again a similitude of multiplier `c`, then `h* h`
  commutes with `g`.
- `conj_similitude_of_commute`: the converse of `commute_gram_of_conj`.
- `gram_change`: the change of Gram matrix under a similitude `p`.
- `frame_similitude`: the similitude equation for `h t h'⁻¹`.

Commuting with `γ` is membership in `M[γ]` by `inRegularAlgebra_iff`. The helpers
`ofSimilitude` and `similitude_ext` build and compare similitudes from a matrix and a
multiplier.

These are the computations of Labesse, Astérisque 257 (1999), §2.5 (pp. 61–62): inside a
stable class, rational classes are described by the Hermitian forms obtained by transporting
the given form to the centralizer.
