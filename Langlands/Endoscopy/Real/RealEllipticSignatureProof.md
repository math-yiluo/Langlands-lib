# The real elliptic signature criterion

`Langlands.Endoscopy.Real.realEllipticSignature` proves both parts of
[`RealEllipticSignatureStatement`](RealEllipticSignatureStatement.md).
For $d\in\mathbb R^\times$ and $n=m+1$, an ordered chart with signs $s$
exists exactly when

$$
 2\#\{i:s_i=1\}=\begin{cases}m+1&d>0,\\m+2&d<0.\end{cases}
$$

Allowing the signs to vary gives the single condition $(-1)^n d>0$.

## Comparing diagonal forms

On a finite coordinate set, let $D_w(x,y)=\sum_i 2w_i x_i y_i$ for
$w_i\in\{1,-1\}$. The lemma `diagonal_iff` proves that $D_v$ and $D_w$
on the same set are isometric if and only if the numbers of positive entries
agree.

An isometry gives an equivalence of the quadratic forms obtained by putting
$y=x$. The lemma `QuadraticMap.Equivalent.sigPos_eq` gives equality of their
positive indices. Mathlib's `QuadraticForm.sigPos_weightedSumSquares` computes
it as the number of strictly positive weights. Here $2w_i>0$ is equivalent
to $w_i=1$. Conversely, choose a bijection from the positive coordinates of
$w$ to those of $v$. `Equiv.extendSubtype` extends it to a permutation $f$
which also matches the complements, so $w_i=v_{f(i)}$. Reindexing the sum
shows that $x\mapsto x\circ f$ carries $D_v$ to $D_w$.

## Two coordinate changes

Both forms use `Index m`, the disjoint union of two copies of `Half m`,
after a real change of coordinates.

* `splitPlanes` sends a complex tuple to its real and imaginary parts.
  Since $\operatorname{Re}(z\overline{z'})=\operatorname{Re}(z)\operatorname{Re}(z')+
  \operatorname{Im}(z)\operatorname{Im}(z')$, each sign occurs twice.
  The index is $2\,\mathrm{positivePlanes}(s)$.
* `modelCoords` sends each hyperbolic pair $(u,v)$ to
  $(a,b)=((u+v)/2,(u-v)/2)$. The identity $2aa'-2bb'=uv'+vu'$
  gives one positive entry per pair. The binary coordinates become
  $(x,\sqrt{|d|}\,y)$, an invertible change since $d\ne 0$. The binary
  pairing $2(xx'-dyy')$ then has first sign positive and second sign
  negative for $d>0$, positive for $d<0$. Counting gives `positiveIndex m d`.

`chart_iff` transports a chart through these two changes to a diagonal
isometry. Composing in the reverse direction constructs a chart when the
counts agree. This preserves the specified order of the output planes.

## Choosing the signs

The prescribed index must be even. If it is $2k$, the two possible index
formulas give $k\le m+1$. `realize_count` chooses a subset of `Half m` of
size $k$ and assigns $+1$ precisely there. Thus evenness also suffices.
For $d>0$ the index is $n$, and for $d<0$ it is $n+1$. The lemma
`index_even_iff` therefore gives $(-1)^n d>0$. For $m=0$ the binary plane
alone admits a chart exactly when $d<0$, with positive sign.

## Relation to the real orthogonal model

The argument derives the criterion directly from the pairing of
[`EvenOrthogonal`](../Classical/EvenOrthogonal.md). AGIKMS, arXiv:2410.13504v3,
§1.2 pp. 16–17 and §A.3 pp. 140–141 specify the quasi-split groups,
antidiagonal form and middle-coordinate descent. Appendix E.1 p. 195
sets up the real even special orthogonal case. The use of elliptic torus
embeddings in Kaletha–Mezo, arXiv:2605.06922v1, §5.2 p. 32 around (5.2.2),
motivates the ordered planes. The proof concerns the real quadratic space
and makes no packet identification.

The retained PDFs are `agikms-2410-13504-v3-pdf` (SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`)
and `kaletha-mezo-2605-06922-v1-pdf` (SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
