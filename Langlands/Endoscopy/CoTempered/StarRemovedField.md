# Strings for the discarded blocks

`StarRemovedFieldStatement` gives a parameter construction for the
good-parity reduction in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §7.1. It applies to a mark in
the domain of `StarCommonField` on a co-tempered presentation.

`starString` takes all translates in the Arthur string of a block, with
Deligne length one. `StarBadLabels` assigns supercuspidal labels to the
discarded blocks of the residual parameter, with agreement of Weil traces.
It includes a GL model for the resulting multiset. For each segment at
exponent zero it specifies a catalog index of Arthur length one whose
first factor has the indicated untwisted trace on the Weil group times
the Deligne group.

From these inputs one obtains `RemovedParameters` for the mark, retaining
the rank, multiset, GL model, common block parameters, strings and indices.
In particular the Arthur tensor identities and the agreement of associated
Artin characters at exponent zero follow from the trace data. The
statement does not construct the labels or the GL model.
