# Split tensor comparison for words

`KPSectionWordData` records four hypotheses on a single pair of families
of local factors. The adelic tensors must satisfy `KPSectionTensorPair`,
which includes continuity, compact support, the local coefficient law
on the cover and the cofinite tail identities. The infinite factors must
match on every paired split translate (`KPSectionInfiniteSlices`). At the
finite places in $V$ the two factors must match, and at every remaining
finite place they must be the standard tail units.

`KPSectionWordData.relation` proves `KPSectionTensorRelation` after inserting
any ordered Hecke word supported outside $V$. It assumes rank $r+1$ with
$r>0$, Mezo's first assumption, tameness outside $V$, uniformizing parameters,
and the topological and Haar measure hypotheses of `kpSectionTensorRelation_of_match`.
The conclusion compares split averages on the orbit of each rational $x$
for which $x^n$ is regular elliptic, with factor `kpSectionSplitScale`.

The ordinary convolution identity `KPSectionTensorPair.linear_word` follows
by applying `kpTraceInsertWordAt.linear` on the restricted product and
identifying each single-place embedding with `kpTraceLinearCoordinate.single`.
If the initial ordinary tensor pulls back to `kpLinearRestrictedTest`,
`linear_word_kernel` therefore identifies the inserted tensor in group scheme
coordinates with `kpLinearWordKernel`.

The proof of `KPSectionTensorPair.insert_word` combines the ordinary identity
with `tameWordFactors.tensor`. Continuity and compact support follow from the
convolution lemmas on the two groups. The character law survives convolution,
and only finitely many factors can change, so the tail conditions persist.
No infinite factor changes. At finite places `tameWordFactors.finiteMatch`
supplies matching even for repeated letters. Mezo's first assumption at
rank two forces $n$ odd, so `kpTraceStarFamily_of_odd` supplies the global
lift with trivial signs. Applying `kpSectionTensorRelation_of_match` on the
resulting slices gives the claimed comparison. The argument concerns regular
elliptic powers and makes no assertion about the other classes.
