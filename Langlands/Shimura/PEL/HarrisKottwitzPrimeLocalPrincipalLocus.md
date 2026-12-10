# The finite principal level locus over ordinary moduli

The identity of the finite compatible action scheme gives an integer-order
action on the pullback of the ordinary polarized family. Localizing this
action gives a prime-local tuple. Its integral full-level lift locus is
clopen, so the inclusion is also a closed immersion. Composing with the
finite action morphism proves that `primeLocalPrincipalLocus` is finite
over the ordinary moduli base.

The polarized comparison between direct and successive pullback
intertwines restriction of the relative action with ordinary base change.
It uses the same abelian-scheme isomorphism as the relative endomorphism
comparison. Transport of integral lifts across this isomorphism identifies
the maps into the clopen locus with the compatible actions whose ordered
marking lifts at all geometric points of the test scheme.

`primeLocalPrincipalLocusDatum` gives the resulting ordinary presentation.
Its comparison under restriction is `primeLocalPrincipalLocusDatum_compIso`.
Given a polarized isomorphism to a pullback of the ordinary base family,
`exists_primeLocalPrincipalLocusDatum` transports the action, classifies it
by a map to the compatible action scheme, and factors that map through the
clopen locus. Over a fixed ordinary base map the resulting action determines
the morphism by `primeLocalPrincipalLocusDatum_action_injective`.

This is the relative construction in K.-W. Lan,
*Arithmetic compactifications of PEL-type Shimura varieties* (2008),
Proposition 1.4.3.3, and R. Kottwitz, *Points on some Shimura varieties over
finite fields* (1992), §5.
