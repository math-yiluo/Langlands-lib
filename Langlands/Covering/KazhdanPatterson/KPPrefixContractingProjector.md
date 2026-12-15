# The contracting projector for a maximal Jacquet shape

`KPPrefixContractingProjectorStatement` concerns the covered prefix element
$t$ of `kpLeviPrefixUniformizerPower` for a two-block maximal Jacquet shape
and the first block. Over a nonarchimedean local field with positive cover
degree $n$, each $k>0$ gives a block scalar $z$ with distinct square entries
on the two blocks and projection of $t^{2k}$ equal to $z^n$. There is an
idempotent $e$ with both $z,z^{-1}$ in $F[e]$ as matrices and
$(z^n)^j$ converging to $e$ as $j$ tends to infinity.

`kpPrefixContractingProjector` derives this form of the hypotheses of
`KPContractingCentralMatchingStatement` by direct computation. Write $p$ for
the chosen uniformizer. Projection sends $t$ to the $n$-th power of the
prefix scalar with entries $p,1$. Use the entries $p^{2k},1$ for $z$.
Their valuations are distinct. In diagonal coordinates take $e$ equal to
zero on the first block and one on the second. The prefix scalar with
entries $b,1$ then equals $e+b(1-e)$. This gives both polynomial inclusions
and reduces convergence to topological nilpotence of $p^{2kn}$.
