# Pairing weak chambers by a convergent Weyl translation

`MatrixChart.ChamberPair P R d a` requires antidominance of $a$, reversal
of the coordinate parameters between $d$ and $a$, and a compact Weyl
representative taking $d$ to $a$ in the convergence cone for $d$.
`HasBlockPermutations` asks for compact representatives of the mirror
families preserving every block. The permutation representatives of
`PrincipalSeriesPermutationRepresentatives` give this property for both
the full group and a standard Levi.

The construction is derived from the two block decompositions in
`SimilitudeLevelLevi`. Take a parameter $f$ decreasing weakly on each
block and compatible with the conjugation symmetry. Let $r$ reverse the
blocks internally and let $s$ reverse the subblocks on which $f$ is
constant. The permutation $x=sr$ preserves the original blocks and
satisfies $f(xi)=f(ri)$. For $i<j$ in one block, $rj<ri$. If the values
there coincide, then $s$ reverses this pair again. Thus $x$ inverts only
pairs with $f(ri)<f(rj)$.

If the parameters of $d$ are $f\circ r$, the matrix tests of
`PrincipalSeriesMatrixChambers` give convergence for $x$ and antidominance
for $xd$, whose parameters are $f$. Starting with a dominant $d$, take
$f$ to be its reversed parameters. Starting with an antidominant $a$, take
$f$ to be its parameters and use the inverse representative to obtain
$d=x^{-1}a$. This works on walls where the full reversal may invert a pair
of equal values.
