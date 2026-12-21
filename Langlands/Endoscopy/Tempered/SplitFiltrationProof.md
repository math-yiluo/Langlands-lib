# Constructing Whittaker lattices in the split groups

`Langlands.Endoscopy.SplitBC.splitFiltration` proves
[`SplitFiltrationStatement`](SplitFiltrationStatement.md) for the split
symplectic and odd special orthogonal groups over a nonarchimedean local
field of characteristic zero. The proof first fixes the chart, the
opposite element, the lattice and the scales. It then uses the given
measure comparison and orbit patch to apply
[`whittakerFiltration`](WhittakerFiltrationProof.md).

## The lattice and the two character tests

Write \(Y\) for the Lie algebra and \(\beta(x,y)=\operatorname{tr}(xy)\).
The block realization in [`splitTrace`](SplitTraceProof.md) gives
symmetry and separation on the left, hence nondegeneracy.
[`splitExponential`](SplitExponentialProof.md) gives a chart \(e\) at zero
with \(e(0)=1\), matrix \(\exp(x)\) on its source and quadratic product
term \(c(x,y)=\tfrac12[x,y]\).

For this chart, [`splitDirections`](SplitDirectionsProof.md) supplies
the principal torus homomorphism \(a\) and an element \(X=\sum_i c_i f_i\)
with every \(c_i\ne0\), where \(f_i\) are the negative simple root vectors.
It also gives a torus element conjugating \(\sum_i f_i\) to \(X\).
[`splitProjection`](SplitProjectionProof.md) gives the strictly upper
triangular projection \(q\) and \(d(x)=[X,x]\). Put \(Z=\ker d\). Then
\(qZ=0\), and the skew pairing \(\beta(dx,y)\) satisfies
\[
 \beta(d(qx),y)=\beta(dx,y-qy),\qquad
 \beta(dx,y)=\beta(X,[x,y]).
\]

The first identity and idempotence of \(q\) allow
[`adaptedLattice`](AdaptedLatticeProof.md) to choose a compact open
additive subgroup \(L\) of \(Y\). Let \(B\) be its annihilator under
\(\psi\circ\beta\). For every \(t\in F^\times\), writing \(N=tL\), we get
\[
 qN\subseteq N,\qquad d^{-1}(tB)=N+Z.
\]
The lemma `trace_bracket` identifies the bracket in the second trace
identity with \(c+c\). Hence the same lattice theorem gives the character
test used in the product calculation. For
\(\alpha_t(y)=\psi(\beta(-t^{-2}X,y))\), it is
\[
 \bigl(\forall y\in N,\ \alpha_t([x,y])=1\bigr)
 \quad\Longleftrightarrow\quad x\in N+Z.
\]

## Accommodating halves and cubic errors

[`splitContraction`](SplitContractionProof.md) chooses \(t_k=s^k\to0\)
with \(s\in F^\times\) and constants \(\delta>0\), \(C\ge1\). Write
\(D(r)\) for the closed ball about zero in the entrywise maximum norm.
For \(t=t_k\),
\[
 D(\delta|t|)\subseteq N\subseteq D(C|t|).
\]
Set \(A=\max(C,|2^{-1}|C)\) and \(r=A|t|\). Since \(r\) tends to zero
through positive values, the chart estimates eventually hold for
\[
 M=D(r),\qquad S=D(Hr^2),\qquad J=D(H^2r^3),
\]
where \(H\ge1\) is the constant from `splitExponential`. The lemma `balls`
uses compactness of closed balls in this finite-dimensional space and
checks three bounds.

* For \(x\in N\), \(\|x/2\|\le |2^{-1}|C|t|\le r\), so \(x/2\in M\).
* For \(y\in S\), \(\|y/2\|\le |2^{-1}|HA^2|t|^2\). Eventually this is
  at most \(\delta|t|\), so \(y/2\in N\).
* For \(j\in J\), \(\|-t^{-2}j\|\le H^2 A^3 |t|\). The locally constant
  character \(y\mapsto\psi(\beta(X,y))\) is trivial near zero. Moving the
  scalar to the second variable gives \(\alpha_t(j)=1\) for all such
  \(j\) at sufficiently large levels.

This allows residue characteristic two. The larger ball \(M\) also
contains \(D(C|t|)\), which will control the next upper factor.

## From the two triangular directions to compact types

The lemma `factor` applies [`exponentialFactor`](ExponentialFactorProof.md)
to the Lie algebra inclusion and the group homomorphism into matrices.
Here the operator norm gives the matrix Banach algebra with its usual
topology. The conclusion uses only a neighborhood of zero. Eventually
\(N\) lies in this neighborhood and in the one from `splitDirections`.
Since \(qL\subseteq L\), every \(x\in N\) admits a factorization
\[
 e(x)=e(v)e(w),\qquad v,w\in N,\qquad qv=v,\quad qw=0.
\]
Put \(E_t(y)=a(t)e(y)a(t)^{-1}\). Reading the entries of \(q\) identifies
its fixed space with the strictly upper triangular matrices in \(Y\) and
its kernel with the lower triangular ones. The triangular criteria thus
give \(E_t(v)\in U\) and \(E_t(w)\in P\), the upper unipotent group and
the opposite Borel. Conversely, membership in each subgroup implies
the corresponding projection identity for a coordinate in \(N\).
The phase on these directions is \(\chi(E_t(v))^{-1}\) and \(1\),
respectively, for the pinned Whittaker character \(\chi\).

With the two character tests and the bounds above,
[`bracketProduct`](BracketProductProof.md) gives a compact open subgroup
\(K_k=E_{t_k}(t_kL)\) with `WhittakerCoordinates`. For a threshold \(k_0\)
where these data exist at every later level, `choose_seq` chooses a
subgroup at level \(\max(k_0,k)\) for each \(k\). Thus the image formula
holds eventually. Applying the remaining conclusions of `splitContraction`
to this formula gives increasing upper factors exhausting \(U\) and
decreasing opposite factors eventually contained in each open subgroup.
For all sufficiently large \(k\), every element of \(K_{k+1}\cap U\) has a
coordinate at level \(k\) fixed by \(q\) in \(D(C|t_k|)\subseteq M\).

Finally, scalar multiplication by a unit is a homeomorphism, so \(t_kL\)
is compact and open. Eventually it lies in the neighborhood on which
the assumed Haar comparison holds for every conjugator. Taking the
conjugator \(a(t_k)\) gives \(\mu(K_k)=dY(t_kL)\). The given
[`OrbitPatch`](OrbitCellStatement.md) for the distribution, dimension,
radii `dilationRadius (t k)` and sets \(X+t_kB\) passes unchanged to
`whittakerFiltration`. Together with closedness of \(U,P\) and local
constancy of \(\chi\) from `splitDirections`, these data give the stable
approximating compact types and normalized phase comparisons in
[`WhittakerLattices`](OrdinaryCoefficientStatement.md).
