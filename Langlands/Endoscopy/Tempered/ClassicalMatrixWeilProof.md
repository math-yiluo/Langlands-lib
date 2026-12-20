# Construction of the classical numerical Weil data

`Langlands.Endoscopy.Tempered.classicalMatrixWeil` proves
`ClassicalMatrixWeilStatement`. The proof uses two ways to realize the
endoscopic toral pairing in the source Lie algebra. This is a linear algebra
argument for the numerical comparison of AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 189–195.

Each constructor of `ClassicalTriple` gives the endoscopic Cartan line
pattern and the three matrix trace descriptions. Let $r$ be the total
number of source Cartan lines. In the split cases `lieDimension` gives
at least $r(2r+1)$ source dimensions. For an even orthogonal group with two
nonempty factors it gives at least $r(2r-1)$, with $r\ge 2$. For unitary
size $r\ge 3$ it gives at least $r^2$. Each bound implies $3r\le\dim V$,
so `matrixWeilData` applies.

In the other cases the proof supplies a linear map $j$ from the product
of the two endoscopic Lie algebras to the source which preserves their sum
pairing. With an empty factor the projection suffices because every matrix
in that factor is zero. For the two unitary groups of size one inside the
group of size two, let $\tau=(0,1)$ in the quadratic extension. Write $x,y$
for the two entries and put $u=(x+y)/2$ and $v=(x-y)/2$. The map is
$$
j(x,y)=\begin{pmatrix}u&v/\tau\\v\tau&u\end{pmatrix}.
$$
The size-one Lie equations give $\bar x=-x$ and $\bar y=-y$. Together with
$\bar\tau=-\tau$ these verify the signed antidiagonal Lie equation entry
by entry. Multiplication gives
$\operatorname{tr}(j(x,y)j(z,w))=xz+yw$. Taking half the field trace
proves preservation of the bilinear form.

Finally `ToralEmbedding.product` transports the triangular decompositions
of the two factors to the space of $\beta'$. On its toral summand, compose
the inclusion with the given product equivalence and then with $j$. The
result preserves the restricted pairing, so `traceWeilData` constructs the
required data and proves both identities with the specified Tate values
and splitting factors.
