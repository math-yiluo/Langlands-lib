# Injectivity on equal real inversion differences

This is the injectivity argument for the equal-real-part factors in the proof of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1 (2), pp. 608–609.
It uses the normalized cocycle of §I.1 (1) and assumes holomorphy on the closed
inversion cone for the chosen parameter system.

The set `equalInversionCone σ` consists of parameters whose real differences
vanish on every inversion of \(\sigma\). An inversion \((i,j)\) of
\(\sigma^{-1}\) corresponds to the inversion
\((\sigma^{-1}j,\sigma^{-1}i)\) of \(\sigma\), so the permuted parameters belong
to `equalInversionCone σ⁻¹`. Closed-cone holomorphy therefore supplies a regular
value for the inverse permutation.

`normalizedValue_injective_of_equalInversions` applies the argument to a fixed
irreducible admissible tempered family under `NormalizedCocycleFor` and
`NormalizedHolomorphicOnReorderings`. The inverse permutation is applied to
one of these reorderings.

The identity presentation gives a regular value for the product
\(\sigma^{-1}\sigma=1\). The cocycle at regular values identifies this
identity operator with the composition of the given value and the value for
the inverse permutation. This composition is injective, so the given value
is injective.
