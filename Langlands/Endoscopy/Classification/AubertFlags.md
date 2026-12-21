# Common flag coordinates for Aubert sums

`EndoscopicWeyl.Parabolic r` describes a flag by a list of positive block
sizes with sum at most \(r\). `PrincipalCuts.standard G` describes a
parabolic by a reflection-stable set of cuts with an orientation bit.
`PrincipalCuts.flagEquiv` identifies the two indexing sets for all
`Index` families except split even orthogonal groups. The argument is
combinatorial and uses the definitions in `EndoscopicWeylSigns` and
`LocalPrincipalSigns`. It gives no identification of subgroups or orbital
integrals.

## Block sizes and positions

`blockEquiv` appends \(r+1-\sum_i a_i\) to the list of block sizes
\((a_1,\ldots,a_k)\), obtaining a composition of \(r+1\). This extra
block is positive, so dropping the last part defines the inverse even for
an empty flag. `positions` applies the composition and cut equivalences
of `BlockShapeCuts` to this composition. Its interior cuts correspond to
the partial sums \(a_1+\cdots+a_j\) shifted down by one.
`positions_card` uses `BlockShape.cuts_card` to count exactly \(k\)
cuts.

## Reflection and rank

For standard degree \(N\), `width` is \(\lfloor N/2\rfloor\), except
for nonsplit even orthogonal groups where it is
\(\lfloor (N-1)/2\rfloor\). In that case the middle cut is forbidden.
`standard_iff` shows that away from the split even family a standard
label has bit `false` and consists of a reflection-stable set whose
smaller orbit representatives all lie below this bound. Here the smaller
representative of a singleton orbit is its sole element.

`mirror` adjoins all reflected cuts. `half_mirror` recovers the
original positions embedded in the full interval, hence `rank_mirror`
counts each orbit exactly once. Conversely two stable sets agreeing on
the smaller representatives agree everywhere by reflection. This proves
the inverse identities for `standardEquiv`. Composing with `positions`
gives `flagEquiv`. There is no residual split \(\mathrm{SO}_2\) correction
in these families, so `flagEquiv_rank` identifies the list length with
`splitRank`. In particular the two conventions give the same power of
\(-1\) in the connected sum.
