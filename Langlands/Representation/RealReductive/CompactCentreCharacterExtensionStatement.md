# Regular character extension through a compact central product

Suppose multiplication from the derived group and the central torus gives
the compact central product of `CompactCentreDerivedProduct`. Use Haar
measures `ν` and `τ` on the two factors, with `τ` of mass one, and their
pushforward `μ` under multiplication. Let `π` be a Hilbert representation
of the ambient group on which the torus acts by a continuous scalar
character `χ`. If the restriction to the derived group has regular
character `ΘD` with respect to `ν`, then `π` has a regular character `Θ`
with respect to `μ` such that `Θ(dz) = χ(z) ΘD(d)` whenever `d` is regular
in the derived group. Both regular characters use the trivial split
character.

This is a consequence of the trace characterization of a regular
character in `IsRegularCharacterFunction`, following Knapp (1986),
§X.1, printed p. 333, and Theorem 10.36, printed p. 372. It applies
to the compact central product in Borel–Wallach (2000), proof of
II.5.4, printed p. 41. The scalar torus action
lets the weighted average of an ambient test function over the torus
compute the same operator in the derived restriction. On regular
elements, central covariance cancels the effect of changing a lift
by the covering kernel.
