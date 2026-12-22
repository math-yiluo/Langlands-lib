# A finite spectral comparison for tempered packet labels

The tempered packet hypothesis in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Hypothesis 5.1.1 (p. 97), gives a subset at each
parameter. The Jacquet arguments of §§7.2–7.3 (pp. 122–129) use the
parameter of a tempered label. `StarSpectralStatement` isolates a sufficient
extra spectral comparison for recovering this information in the table.
It does not derive the comparison from Hypothesis 5.1.1.

For a key `x`, evaluate the twisted character on the first member of each
principal matching pair and every ordinary packet character on the second
member. `StarSpectral.space` is their finite span as functions on these
pairs. `StarSpectral.InRange` compares distinct tempered keys for the same
group of standard degree at most the bound, with the first key of good
parity. For each such pair assume a sesquilinear form on the two spans,
conjugate linear in the first variable. Its value on the two twisted rows
must vanish. On ordinary rows its real part must be nonnegative, and
strictly positive for the same irreducible class of the same group. No
vanishing is required between different ordinary labels.

Assume `L.TemperedInput G` and this comparison for the transfers at `K`
with bound `G.degree`. In the table restricted by `StarBounded.cut`, the
group and irreducible class then determine a tempered occurrence of good
parity. Also, every tempered key with a label in common with such an
occurrence has good parity. These give the injectivity needed by the
Jacquet table and the parity condition in `InitialBranchComparison`.
