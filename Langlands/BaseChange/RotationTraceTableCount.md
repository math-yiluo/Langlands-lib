# Tables with scaled row sums and equal column sums

`RotationTraceTableCountStatement` gives the table count used in the proof of
Waldspurger's V 11(1). For positive integers \(r,s\) and a block shape
\(\alpha\) of \(s\), it counts the tables with row sums \(r\alpha_i\), with
\(r\) columns each of sum \(s\), and with entries in \(\{0,1\}\). The count is
one when \(\alpha\) consists of \(s\) singleton blocks and zero otherwise.
The source takes \(s=m/e\) and denotes this set by
\(M^1(r\alpha,(m/e)^r)\).

## Proof

Each row contains \(r\) entries bounded by one, so \(r\alpha_i\le r\).
Canceling the positive factor \(r\) and using positivity of \(\alpha_i\)
gives \(\alpha_i=1\) for every row. The total size of \(\alpha\) is \(s\),
so its length is \(s\). If \(\alpha\) has any larger part, the filtered
finite set is empty.

For the singleton shape, the all-ones table has the required row and
column sums. Any other member of the filtered set has row sum \(r\) in
every row. Since each entry is at most one, equality with the sum of
the all-ones row forces equality entry by entry. Extensionality then
identifies that table with the all-ones table.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires et le lemme fondamental*, proof of Lemma V 11, formula (1),
printed p. 877.
