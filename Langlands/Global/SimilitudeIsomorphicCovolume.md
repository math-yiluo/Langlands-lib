# Similitude covolumes under rational algebra equivalences

Let \(B\) be a finite-dimensional simple rational algebra. If a rational algebra
automorphism intertwines the involutions \(\sigma\) and \(\tau\), their adelic
slice equivalence carries the rational subgroup for \(\sigma\) onto the rational
subgroup for \(\tau\). The induced homeomorphism of left quotients is
`similitudeSliceQuotientHomeomorph`.

The theorem `AreTraceCompatible.map_adelicSlice` transports the ambient Haar
measure under the same equivalence. At the real place it transports the trace
density on the skew elements and uses uniqueness for that density. At the
finite places it uses `AreFiniteCongruenceTraceCompatible.eq_map` for the
inverse of the scalar extension of the rational automorphism. The transported
ambient Haar measure and the target Haar measure then give the same value to
a rectangle of compact identity neighbourhoods. Its mass is positive and
finite, so uniqueness up to scalar forces the two measures to agree.

The theorem `AreTraceCompatible.map_sliceQuotient` uses
`QuotientIntegration.isCompatible_map_count` to transport the Weil integration
formula with rational counting measure. The rational subgroup is closed and
discrete, so uniqueness of the compatible quotient measure identifies the
pushforward with the target quotient measure. Taking the mass of the full
quotient gives `similitudeCovolume_eq_of_rational_algEquiv`.

This is the rationally isomorphic case of the comparison in
`UnitarySimilitudeInnerTwistCovolumeStatement`. Its proof uses the transport
and uniqueness arguments above.
