# Transfer of the added factors in the ordinary restriction

`Langlands.Stabilization.MWUnitTransferStatement` supplies the two
enlarged transfer conditions in `System.OrdinaryRestriction` from
local matching of the added tests. The application is the ordinary
case of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2 (`moeglin-waldspurger-2016-twisted-stabilization-2`),
VI.5.2, p. 694, and VI.5.5, p. 697. Their recursive subtraction uses
the data at \(V\). The ordinary expansion at \(W\supseteq V\) can also
involve data ramified at a place in \(W\setminus V\).

The distinction between extension by the unit and zero is the one in
Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), §8, pp. 107–108, the definition
preceding Corollary 8.2 and (8.3). The deduction here uses the matching
rows of the actual `RealizedTransfer` at \(W\). It applies at arbitrary
\(V\) with the local hypotheses below. In particular it does not infer
the local identities at exceptional places from that corollary.

## Local hypotheses

Write \(B(V)\) for `blocks V`. This includes the single joint infinite
block. Thus \(B(W)\setminus B(V)\) consists of finite places. The
source and target tests at \(V\) are arbitrary elements of the finite
tensor products. `transition` adjoins the specified factors at the
added places. In the application these are hyperspecial units, with
mass one in the canonical measure of MW VI.1.1, p. 592, expressed in
the chosen local test coordinates. The implication works for any
added tests satisfying the stated rows.

* `WithUnits` takes a matching pair \(x,y\) on \(B(V)\), in the sense
  of `MatchingFamily.MatchesAt` for the matrix of the realized datum.
  At each added place \(v\) one requires `MatchesLocal` for the source
  and target factors \(a_v,b_v\). That is, on every strongly regular
  row the stable orbital integral of \(b_v\) equals the transfer row
  applied to \(a_v\). The source restriction of the extended \(x\)
  must be \(t\). The specified auxiliary test \(g\) must equal the
  target restriction of the extended \(y\) modulo the stable kernel.
* `WithZero` only requires an extended source test restricting to
  \(t\), with one added factor \(a_v\) matching zero. This is the
  local vanishing hypothesis for a datum ramified at an added place.
  There is no matching condition on the other factors in this case.

`AuxiliaryTransfer.UnitLift` records either construction for an entry
of a `RealizedTransfers` family. The second gives auxiliary test zero.
The first also allows zero if witnessed by a matching pair. The
exceptional set for the realized transfer lies in \(W\) by `good`.
Matching on \(B(V)\) concerns just those rows and does not require
the exceptional set to lie in \(V\).

## Restriction

Fix a system over a number field, an inner entry, a class and a test
\(f\), and an ordinary coefficient case at \(W\) with
`ProperTransfers.Matches`. Fix a finite set of parts and a test \(t\)
at \(W\). `System.RestrictionFromUnits` retains the invariant expansion,
weight-preserving injection \(\sigma\), linear auxiliary extensions and
the lower expansions on every smaller-group test of
`System.OrdinaryRestriction`. For an old datum \(j\) it requires
`UnitLift` for \(t\) and the extension of `S.lowerTest i j f`. For an
entry outside the image of \(\sigma\) it requires `UnitLift` for \(t\)
and zero.

At \(W=V\) the added product is empty. The old matches still require
compatibility of the chosen test and the lower maps with transfer.
They may depend on the MW stable class. A whole geometric part can
contain several such classes, so isolating the prescribed evaluations
on those parts remains an input.
For a strict enlargement, the tensor calculation concerns transfer
only. The invariant and lower expansions are separate hypotheses.
An identification across levels has to account for the weighted Levi
terms of MW VI.2.3(9), p. 627.

The conclusion is the existence of an `OrdinaryRestriction` for the
same inputs. In particular the extended lifted transfers match \(t\)
and every endoscopic basis value on \(t\) in the auxiliary image of
a new datum is zero. This step derives the enlarged identities from
the local ones without assuming stability of the parent distribution.
