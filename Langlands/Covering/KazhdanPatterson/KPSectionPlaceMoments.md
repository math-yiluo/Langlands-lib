# Character moments at a distinguished finite place

`IsPlacedSectionFamily` combines the power family conditions of
`KPSectionPowerFamily` with the two local coordinate identities from
`KPSectionPlaceFamily` and an auxiliary pair at a distinct finite place.
The two identities and the auxiliary pair only need to be checked at the
initial power index. In the power family the archimedean factor at moment
$k$ has index $2k+1$, so moment zero uses the convolution square.

For a bicontinuous identification of the original local field with the
completion, the following results give character expansions on the original
tests. Both use the same split Haar measure and scalar one for the normalized
adelic tests.

* `IsPlacedSectionFamily.linearMoments` uses the image of the norm-one
  Haar measure and the supercuspidal condition of the linear auxiliary test.
  Unimodularity gives inversion invariance at the distinguished place.
* `IsPlacedSectionFamily.coverMoments` works for any bi-invariant Haar
  measure on the quotient by the lifted split centre. The proof obtains a
  nonzero finite invariant measure from `kpTraceCoverMeasure` and chooses
  local split data at the distinguished place. The local cover is unimodular
  by its open projection with compact kernel onto the general linear group.
  The auxiliary pair supplies the covering supercuspidal test.

Both proofs use `KPSectionPowerMoments` and then pull back the local
characters with `HasCharacterMoments.pullback`. This leaves the quotient
trace moments unchanged.
