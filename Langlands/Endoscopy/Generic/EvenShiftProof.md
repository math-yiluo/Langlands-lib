# The rational chain and the split fork

The theorem `evenShift` proves `EvenShiftStatement` for the point
\(x=S/2\), where \(S\) is `EvenShift.shift`.

The entry calculation follows the one in
[`Langlands.Endoscopy.Tempered.EvenTraceProof`](../Tempered/EvenTraceProof.md),
with the rational permutation `EvenShift.mirror`. The Gram matrix has
one nonzero entry in each row, in the column given by `mirror`. If
its value in row \(i\) is \(w_i\), the Lie equation reads
\[
 z_{ij}w_i+w_jz_{\bar j,\bar i}=0 .
\]
Pairing each elementary shift with its reflected term gives an
infinitesimal isometry. The equation also makes the contribution of
the reflected term to the trace equal to that of the original one.
This proves the trace identity after division by two.

Each nonzero entry raises the level by one. Consequently \(S^k\)
vanishes in rows of level less than \(k\). Except for the second
middle axis, every axis of positive level has a predecessor that
\(S\) carries to a nonzero multiple of that axis. Induction gives a
column of \(S^k\) supported exactly at any such axis of level \(k\),
starting with the identity matrix at level zero. The maximum level
gives \(S^{2m}\ne0\), while the row bound gives \(S^{2m+1}=0\).

Commuting a Lie matrix past the indicated power shows that its
column at the chosen axis vanishes in every earlier row. The Lie
equation gives the missing column at the second middle axis. Rank
and nullity together with `evenRegularRank` and
`EvenLowerRank.dimension` yield the centralizer dimension.

For the split form, multiply each elementary pair on the left by
`changeBasis`. Along the hyperbolic chain this agrees with multiplying
the change of basis on the left by a single negative simple matrix.
At the binary plane one obtains the sum of both fork matrices. Sum
these identities and cancel the invertible change of basis given by
`sourceStatement`. Each negative simple coefficient for the normalized
point is \(1/2\).
