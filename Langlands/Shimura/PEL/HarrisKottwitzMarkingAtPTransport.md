# Changing the abelian scheme of a virtual frame

`VirtualDatum.PairedFrame` records the coordinates in `IsVirtualFrame`
for a specified rational form. It uses the canonical Weil comparison of
$p$-divisible groups and evaluates the pairing directly on rational vectors.
This version is useful when comparing the polarization of a virtual object
with a form on another abelian scheme.

`isVirtualFrame_iff_nonempty_pairedFrame` proves the equivalence. Naturality
at the identity shows that any Weil comparison satisfying the character
condition agrees with the canonical one. The formula for `frameOperator`
then lets us cancel the common denominator in the pairing. In the reverse
direction `exists_scaled_dual` clears a denominator for each second argument.

`PairedFrame.pullback` transports the frame along a rational isomorphism
that intertwines the algebra action and the virtual endomorphism and pulls
back the specified form. Precomposition by the crystalline pullback of the
inverse isomorphism preserves spanning and injectivity. Functoriality of
crystalline pullback gives the action and period equations, and compatibility
with Frobenius gives the semilinear equation. `pullEquiv_frameOperator`
transports the pairing without changing the scale. `MatchesAtP.pullback`
applies this construction to the changed forms of two virtual data.
