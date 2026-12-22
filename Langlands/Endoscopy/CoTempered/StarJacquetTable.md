# Jacquet tables in the bounded tempered range

This construction combines the packet table version of the derivative
criterion with the odd restriction argument in Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Theorems C.4.3 and C.4.4(1)
(pp. 174–175), for use in §7.2 (pp. 122–125).

Assume the finite spectral implication, independence of local characters
and the Jacquet criterion. For an assignment `L`, a group index `G` and a
field tag `K`, assume `L.TemperedInput G`, the pairing bijections at
all tempered parameters through degree `G.degree`, and the finite spectral
comparison at `K` of [StarSpectral](StarSpectral.md). Restrict occurrences
to this degree range. The pairing bijections persist in range, and a
tempered label shared with a tempered occurrence of good parity forces
good parity at the other parameter.

For this restricted table `StarTableData` fixes the block labels and
Jacquet operators and assumes that the operators count the Jacquet
multiplicities of the given Levi and segment models. At every present
block of length at least two, `StarTablePower` supplies the shortened
parameter, the residual group after the cuts, factorial divisibility for
multiplicity greater than one, the even orthogonal twist comparison when
applicable, and the supported character identity. At a vanishing full
power of odd multiplicity, `StarTableRestrictions` requires the previous
derivative decomposition, the cuspidal derivative laws and the two
induction restrictions on parameters and pairings.

`StarJacquetTableStatement` constructs a `JacquetTable` on exactly these
labels and operators and gives its `Previous` property. The comparisons
of powers and the restriction laws remain hypotheses.
