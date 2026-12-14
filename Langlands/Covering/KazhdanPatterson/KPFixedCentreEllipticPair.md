# Elliptic matching pairs with prescribed traces in a fixed central sector

`kpTraceTransferFactor` is the nonzero multiplier
$C=|n|_F^r/\mathrm{kpCharacterLiftConstant}(F,r,n,c)$ from the local trace
identity `kpTrace_of_characterLift`. The absolute value is residue normalized.

`exists_kpEllipticIndicatorPair` concerns a Steinberg cover for the Hilbert
pairing or its inverse under the stated defect and centrality hypotheses.
Fix the Haar measures on the ordinary scalars and the covering group, together
with the coefficient character. One can choose Haar measures on the ordinary
group and covering centre as follows, uniformly in the family and central sector.
Consider any family of character lifts with a common unitary full central
character and essentially square-integrable ordinary representations. Choose
an index $t$ and a set $A$ of indices representing only finitely many covered
isomorphism classes. There is a pair of tests with these properties.

* The covered test is supported over actual regular elliptic powers. Its
  ordinary star pullback is supported on the regular elliptic locus. They
  satisfy `AreKPCentralAverageMatching` for every ordinary scalar character
  with open kernel.
* At every index the covered trace is $C$ times the ordinary trace.
* On $A$ the ordinary trace is one for covered models isomorphic to the model
  at $t$ and zero otherwise. The theorem makes no finiteness assertion about
  the set of types in the full family.

The proof combines local consequences of the character identity for use at
an auxiliary place in the global comparison. The scalar power relation implies
triviality of the ordinary scalar characters on the roots of unity. By
`hasKPFixedCentreTypeEquivalence_of_lifts` the ordinary models are square
integrable in one central character and detect precisely the covered types.
Take an ordinary pseudo-coefficient at $t$ and use `exists_kpEllipticPowerTest`
to reproduce its traces on a finite set of representatives. Multiply the
covered test by $C$ and apply `kpRegularStarPullbackTest`. Regular ellipticity
of a power implies regular ellipticity of its root. The trace identity then
cancels the multiplier and equivalences transport the prescribed traces to $A$.
