# Uniform torus count on the integral support

This is a conditional counting step for the local comparison in
Halleck-Dubé, Lemma 16.20, pp. 158–159. For a torus $T$ over $F$, let $L$
be the maximal unramified extension and $J$ a subgroup of $T(L)$.
`TorusOrders.positionCount` counts the double cosets meeting

$$\{t\in T(L)\mid t^{-1}\sigma(t)\in J\text{ for all }\sigma\in
\operatorname{Gal}(L/F)\}.$$

On the right we divide by $J$. On the left we divide by the valuation
translations from $T(F)$ extended to $T(L)$. The count uses extended
cardinality, allowing infinity.

Assume `UnramifiedIntegralOrbit` for the distinguished point of a normalized
local family in a toral model of its Levi. A rational class contributes to
`baseSupport` exactly when there is an `IntegralTransport` from its endpoint
to the distinguished point (`mem_baseSupport_iff_transport`). In the forward
direction we use transitivity. Conversely the identity position satisfies
the twisted fixed coset test, so descent supplies an integral translate.

For a torus representing the distinguished centralizer, take $J$ to be its
subgroup of integral points cut out by the Levi model. Then
`baseCosetCount_eq_positionCount` computes the count of every supported
class by the same `positionCount`. Indeed, `UnramifiedIntegralOrbit.fixed_iff`
gives the right saturation of the torus positions, and
`StabilizerTorus.transported_translations` identifies the translations.
`CosetRepresentatives.saturate` carries double coset representatives through
this description without changing their index set.

Finally, `baseCount_eq_positionCount` sums over the support when the class
weight is one there. The result is its cardinality times the real value of
the common count, embedded in the complex numbers. This formula alone does
not give nonvanishing, since conversion to real sends infinity to zero.
