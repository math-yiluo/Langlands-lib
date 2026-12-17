# Regularity under variation of an auxiliary place

`KPTraceCoverData.AuxiliaryRegularity` at a finite place $v$ requires
smoothness of the ordinary factors at infinity, the archimedean
convolution condition for the cover, and local constancy on both sides
at finite places. At some finite $w\ne v$ it also requires `SelectedTest`
for some matching functions with supercuspidality imposed and the elliptic
support flag off.

`AuxiliaryRegularity.regular` extracts the two operator hypotheses
`kpTraceLinearRegularity` and `CoverRegularity` by using the vanishing
conditions at $w$. `auxiliaryRegularity` proves `AuxiliaryRegularityStatement`,
which gives both operator hypotheses after `varyLinear` and `varyCover`
with arbitrary test functions and scales at $v$. All infinite factors and
both factors at $w$ are unchanged. At $v$, scaling preserves local constancy,
as do the projection to the anti-genuine part and composition with the
homeomorphism to twisted coordinates on the covering side.

The separate identity `kpTraceInsertWordAt.update` shows that a replacement
at a coordinate disjoint from all letters commutes with the ordered
convolutions. Its proof inducts on the word, commuting two updates at
distinct coordinates in the induction step. This allows regularity of
the varied factors to be used before the insertion of a word.
