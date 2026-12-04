# Restricting the arithmetic Kummer line to a punctured end trait

In the Kummer computations of Laumon (1987), Proposition (2.5.3.1), printed
pp. 165–167, the uniformizer at infinity is the reciprocal of the global
line coordinate. The two maps from the punctured trait to `𝔾_m` also agree
on the arithmetic field of constants.

`puncturedEndToGm_eq_uniformizer_pow` proves this comparison by the structure
map and the pullback of the coordinate unit. The exponent is one at `0`
and `0′`, and minus one at `∞` and `∞′`. This comparison holds over any field
`k`. The Kummer isomorphisms take `k` finite, `ℓ` prime, a chosen
primitive `n`-th root of unity in `k`, and any character of `ℤ/n` with
values in `PadicAlgCl ℓ`, as in Remarque (1.1.3.7), printed p. 140. The
Kummer lines are those defined from this primitive root. The comparison
`endUniformizerKummerPullbackIso` uses exactness of derived pullback and the
compatibility of the condensed-module realization with pullback of lisse
sheaves. Finally, `endCoordinateKummerPullbackIso` composes these isomorphisms
with `kummerLineInversionIso` at the two infinity ends. The complexes and
isomorphisms are arithmetic over the punctured end field.
