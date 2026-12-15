# Restricting the free places to regular powers

For the near spectrum in the fixed-centre version of the argument of
Flicker–Kazhdan (1986), §28, the source model and the competing models at
$v$ all carry the same restriction of the global central character.
`KPTraceCoverData.near_free_interpolation` proves that any test at $v$ can
be replaced by one supported above regular semisimple $n$th powers with
identical traces on any prescribed finite subfamily. The proof extracts
irreducibility, genuineness and scalar action from the two cases of
`IsNearModel` and applies `exists_kpFreePowerTest` on the finite subtype.

`KPTraceCoverData.HasNearPowerComparison` is a sufficient hypothesis for
`HasNearRayComparison`. Keep the same choices of moving place, level and
auxiliary rows. For each selected row require `HasKPFiniteSlices` and the
ray identity for free tests supported over regular powers. The finiteness
condition allows arbitrary tests at the other free places.

`KPTraceCoverData.nearRay_of_nearPower` applies
`HasKPRestrictedRayComparison.extend` with the interpolation just proved,
first to the source row and then to each row detecting a missed competitor.
This reduction leaves both the restricted identities and finiteness open.
