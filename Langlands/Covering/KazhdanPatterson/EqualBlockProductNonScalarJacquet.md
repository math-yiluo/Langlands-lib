# An equal-factor realization with non-scalar Jacquet action

## Statement

`exists_kpEqualBlockProduct_nonscalarJacquet` works on the cover `σ` of
`GL_{2(r+1)}(F)` with the two-block shape `B = (r+1, r+1)`. It takes a block
cover datum and a genuine smooth representation `π` of the twisted
`GL_{r+1}` cover, where `π` is admissible, irreducible and carries an
invariant positive form. It also takes a uniformizer `ϖ`. It concludes that
there are a central character `ω` of the ambient cover and a genuine smooth
representation `τ` of the covered Levi `leviPreimage B σ` such that:

- `τ` is a realization of the metaplectic tensor product of `(π, π)` with
  ambient central character `ω`, in the sense of
  `IsGenuineMetaplecticTensorProduct`;
- `τ` is admissible and unitarizable;
- some element `z` of the center of the covered Levi acts on `τ` by a scalar
  `c₀`, while `z` does not act by `c₀` on the normalized Jacquet module of
  the normalized induction of `τ` along the upper parabolic of `B`.

The statement is an internal step towards irreducibility of the square of a
quasicuspidal representation. Its test sections come from the block cell
identity of Kaplan–Lapid–Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), §6.3, Lemma 6.8(2), equation
(6.9), p. 1077, applied to big-cell vectors as in their (6.11).

## Proof

The determinant-power tensor of the two factors and its finite-index
coinduction to the covered Levi are admissible and unitarizable. Compact
open subgroups are cofinal in the covered Levi, so the coinduction is
semisimple (`admissibleUnitarySemisimplicity`).

`exists_kpPowerCoinduction_centralDifference` provides a central element `z`,
a scalar `c₀` by which `z` acts on the coinduction, a vector `v`, and a
section `f` of the normalized induction. Each value of `f` is zero or lies in
the parabolic orbit of `v`, and the Jacquet class of `f` is not scaled by
`c₀` under `z`. This uses the squared equal-factor coefficient.

The detection lemma `exists_irreducible_summand_of_nonscalar_localization`
then gives an irreducible summand `U` of the coinduction, with an injection
and a surjection, on which the normalized Jacquet action of `z` is still not
scalar `c₀`. The injection gives admissibility, unitarizability and the
genuine coefficient action of `U`, and it shows that `z` acts by `c₀` on `U`.
The surjection from the power coinduction makes `U` a realized product for
some ambient central character
(`IsGenuineMetaplecticTensorProduct.of_powerCoinduction_quotient`).
