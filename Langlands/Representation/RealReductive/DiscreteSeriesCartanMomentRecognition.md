# Recognition of discrete series by compact Cartan moments

`HasDiscreteSeriesParameterRealization` extracts the realization clause of
`SemisimpleDiscreteSeriesParametrizationStatement` at a fixed Cartan and
measure. It asks for a discrete series with the prescribed formula for
every regular Harish-Chandra parameter, with the Hilbert space in the
specified universe. The converse problem is exhaustion, finding a
parameter for every irreducible discrete series.

This module derives exhaustion from realization and the three moment
hypotheses A8–A10 of [WP7A](../../../notes/representation/real-reductive-groups-design.md).
The argument works for a connected group with a compact Cartan, a choice
of which forces the norm-one group to be the whole group. Only the final
application to the Weyl expansion restricts the moment hypotheses to
connected semisimple groups with finite centre.

## Comparing two presentations

`eq_on_compactCartan_of_same_characterFormula` proves uniqueness on the
regular torus for a fixed parameter. For each Weyl class, choose the same
representative in both presentations. It determines both the determinant
and the differential of the character in the corresponding numerator term.
By `compactCartanExponential`, the character values agree everywhere on
the compact Cartan. In the denominator, evaluation on a nonzero vector in
the opposite root space identifies both proposed scalars with the same
Cartan root character. This character differs from one at a regular point
by `cartanRootCharacter_ne_one_at_regular`. Thus the finite product cancels.
There is no need to identify the Weyl orbits of distinct parameters.

`cartanMoment_eq_of_same_characterFormula` applies this equality inside
the outer integral over the regular torus. Values off this set play no
role, and the orbital integral factor stays unchanged.

## From a coefficient to a parameter

`hasDiscreteSeriesParameterExhaustion_of_cartanMoments` takes an irreducible
discrete series $\pi$. Density of compact-finite vectors in the underlying
Fréchet representation supplies a nonzero such vector $x$. Apply A8 to
$f(g)=\langle x,\pi(g^{-1})x\rangle$. Since $f(1)=\|x\|^2\ne 0$, A9 gives
a regular parameter and a function with its formula having nonzero moment
against $f$, using probability Haar measure on the compact Cartan.

Realize this parameter by a representation $\sigma$. Its split character
is trivial since the split component lies in the norm-one group. The
comparison above gives the same nonzero moment for its regular character.
A10 now gives a bounded intertwining isomorphism from $\pi$ to $\sigma$.
`hasTraceOn_of_continuousLinearEquiv` transfers the trace back along its
inverse. This proves that $\pi$ itself has the specified parameter.

`discreteSeriesCartanExpansion_of_cartanMoments` applies this result on
the semisimple factors in `discreteSeriesCartanExpansion_of_derived_models`.
It assumes the compact central product on the identity component of the
norm-one group, and realization and A8–A10 on the factors. Its conclusion
includes the disconnected case by `DiscreteSeriesCartanExpansionStatement.disconnected`.
