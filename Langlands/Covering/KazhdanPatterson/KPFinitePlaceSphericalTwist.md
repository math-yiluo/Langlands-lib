# The unramified twist of the tame finite-place inducing character

`KPFinitePlaceSphericalTwistStatement` relates the local and adelic twists
at a tame finite place of a number field containing the required roots of
unity. It uses the character restriction of `KPFinitePlaceCenterRoots`
and the one-place height computation of `KPFinitePlaceUnramifiedHeight`.
The hypotheses include the prescribed inverse-pairing values on the
Steinberg torus defects, a normalized integral splitting, and a canonical
tame inducing character whose central character is the pullback of the
adelic character along `kpFinitePlaceAdelicCenterToPowerCenter`. For every
complex tuple the local twist stays canonical tame. Its central character
is unramified and is the pullback of `kpEisensteinTwist` along the same map.

The local torus twist is the Iwasawa multiplier of the diagonal projection.
This multiplier is one on integral points, which preserves triviality on the
intersection of the inducing subgroup and the integral lift. The lifted
integral power diagonals lie in that intersection, giving unramifiedness.
On the local center, the adelic insertion projects to a diagonal matrix
with coordinates given by `kpPowerCenterCoordinates`. Taking the compact
factor to be the identity gives its Iwasawa height. The one-place height
identity then matches the local torus twist with the adelic height factor.

This comparison applies the canonical extension for the unramified principal
series in Kazhdan and Patterson, *Metaplectic forms*, §I.1, to the finite-place
factors in the adelic intertwining integral of §II.1, pp. 109–112.
