# Corrected spherical units at outside places

Let $J$ be `traceLocalEquiv`, from the twisted cover to the local factor of
the restricted product. For an automorphism $e$ in the twisted coordinates,
`localCoverChange` is $a=JeJ^{-1}$. The test `correctedCoverUnit` is the
scaled covering unit composed with $a^{-1}$. For $e$ coming from a level
correction, `localCoverChange_spec` and `localCoverChange_homeo` follow from
transport of power coordinates and the homeomorphisms for the two local
models of the cover.

The corrected test is unchanged for a trivial correction. At a tame place
it is left invariant under $Je$ of the split integral level, by the original
unit's invariance and `traceLocalEquiv_level`. `localTest_corrected` proves
continuity, compact support and the coefficient transformation law for the
corrected test paired with the scaled linear unit. The proof pulls back
these properties along the homeomorphism fixing the coefficients.

For compatible global central characters and their local restrictions,
`correctedSphericalPair` assumes that the linear restriction is unramified
and that the covering correction satisfies `IsLevelCorrection`. The central
average of the corrected test pulled back along $a$ is the average of the
original unit with the pulled back character by `kpTraceCoverChange.average`.
The new character is trivial on the central part of the lifted level. It
retains the coefficient and scalar power values, since $e$ fixes these
elements. The normalizations `kpTraceLinearTailUnit_scale` and
`kpTraceTailUnit_scale` now give the spherical unit values on the two sides,
with the covering function read in twisted coordinates via $J$. This uses
the same central measures as the original averages.
