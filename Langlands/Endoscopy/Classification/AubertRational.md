# Rational orbital integrals as measured principal orbits

`Rational.source` uses the full centralizer with trivial character. The
component index formula identifies its value with the neutral convention.

This is the specialization of `SimultaneousTransfer.Source` and
`SimultaneousTransfer.Stable` to the measured orbits of `LocalPrincipalTerms`
over a nonarchimedean local field of characteristic zero. The rational group
uses its point topology, the specified ambient Haar measure, and the whole
group as its open subgroup. Both embeddings of regular points are injective
because the representative is unchanged. Both multipliers are the positive
real square roots of the absolute moving determinants used by
`sqrtDiscriminant`, with positivity from `AdjointPower`.

## Twisted source

Let $H$ be the neutral subgroup of the full twisted centralizer $Z$, and
$k$ its rational component index. The measures supplied by `Source` satisfy
the compatibility in `Components`. By `centralizerIndex`, projection sends
the measure on the left quotient by $H$ to $k$ times the one for $Z$.
The integrand for the trivial character on the first quotient is the
pullback of the continuous integrand on the second. Integrability on the
first quotient thus implies integrability on the second since $k$ is finite
and positive. `source_value` applies `Source.inv_index_mul_normalized` of
`MatchingSum` to give the value $k^{-1}$ times the normalized source form.

## Ordinary target

`Ordinary` specifies the identity twists, identity projection on rational
points, trivial central character, and equality of the neutral subgroup
used by each projected measure with the full ordinary centralizer. This
last equality is an explicit hypothesis. A Schwartz–Bruhat function itself
lies in the auxiliary test space, since the image of the center lies in the
kernel of the projection and the projected support is compact. The lifted
action then agrees with ordinary conjugation. `target` transports the
measure across the centralizer equality. `target_value` identifies the
resulting integral with the individual `Stable.normalized` form, using the
same restriction identity as for integrability. These constructions assume
`Source.Converges` and `Stable.Converges` respectively.
