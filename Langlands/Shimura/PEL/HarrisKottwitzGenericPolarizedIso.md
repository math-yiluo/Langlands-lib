# Rationalization of prime-to-\(p\) isomorphisms

`PrimeToPIso.toRationalActionIso` applies the change of coefficients from
\(\mathbb Z_{(p)}\) to \(\mathbb Q\) to an isomorphism of prime-local
Harris tuples. The two sides of the rational intertwining equation are
rational-linear in the algebra element. The localized equations give
equality on the order basis, which is also a rational basis.

The localized dual pullback is computed by composition with the actual
localized dual homomorphism. The coefficient change commutes with both
operations. Consequently, if the localized isomorphism has multiplier \(r\)
and the two polarization numerators have denominators \(N_X\) and \(N_Y\),
then the rational isomorphism carries the numerator for the target to
\(rN_Y/N_X\) times the numerator for the source. This gives
`PrimeToPIso.rationalNumerator_pullback` using the dual pullback of actual
rational homomorphisms, and `PrimeToPIso.toGenericPolarizedAction_multiple`
expresses that equation in the rational level tower. The localized morphisms are those of Kottwitz,
*Points on some Shimura varieties over finite fields*, §5, pp. 389–390.
