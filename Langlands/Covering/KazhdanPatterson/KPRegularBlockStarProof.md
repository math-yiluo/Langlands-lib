# The corrected star of a block embedding

`Langlands.KazhdanPatterson.kpRegularBlockStar` proves
[`KPRegularBlockStarStatement`](KPRegularBlockStarStatement.md). Write
\(g=\operatorname{diag}(g_i)\) and \(d_i=\det g_i\). For the concrete
Steinberg family in the statement, if \(g^n\) is regular semisimple, the first
coordinate of the corrected star of \(g\) equals the product of those of the
\(g_i\). The proof works for every determinant twist and for either convention
for the Hilbert pairing \(H\).

## The power calculation

`lift_succ` expands the first coordinate of the next power of a section
by evaluating its cocycle at \((g^m,g)\). A bimultiplicative factor contributes
its value at \((g,g)\) to the power \(m\) at this step, hence to the power
\(N=\binom n2\) in the final lift. In `twist_lift` the resulting factor is
\((H(\det g,\det g)^c)^N\). The determinant correction in `corrected` is
exactly its inverse.

For the untwisted cocycle, `kpHilbertFamilyBlockMapData` at parameter zero
has cochain one. Its compatibility gives the product of the internal
cocycles times the mixed torus pairing. Applying the same induction in
`block_lift` leaves the mixed factor
\[
  \prod_{i<j} H(d_i,d_j)^N.
\]
For odd \(n\), \(n\mid N\) and this product is one. For even \(n\),
\(N=(n/2)(n-1)\). By `kpHilbertPairing_pow_half` and the oddness of \(n-1\),
the product is the image under `kpSignRootOfUnity` of
\(w=\prod_{i<j}(d_i,d_j)_F\), where parentheses denote the quadratic Hilbert
symbol. This exponent calculation follows the one in `KPEvenStarScalar`.
The rest of the argument for even \(n\) shows that the star sign contributes
the same \(w\), so `comparison` cancels the two factors using \(w^2=1\).

## Roots and irreducible factors

Over an algebraic closure, diagonalize \(g^n\). Its diagonal entries are
distinct, and \(g\) commutes with it, so \(g\) is diagonal in this basis.
The eigenvalues are nonzero and no two sum to zero, since opposite entries
have equal even powers. A repeated choice of the same entry gives a nonzero
sum by characteristic zero. In `root_data` the determinant becomes the
product of the eigenvalues and the root sum discriminant \(R(g)\) becomes
the product of their sums over unordered pairs of distinct indices.
The same argument applies to each block since its power's characteristic
polynomial divides that of \(g^n\). The diagonalization, transport of \(R\)
and norm calculations adapt arguments in `KPStarSignScalarLawProof`.

Let \(s\) be the multiset of normalized irreducible factors of the
characteristic polynomial. For \(P\in s\), write \(A=F[X]/(P)\) and let
\(x\) be its distinguished root. For \(Q\in s\) put
\[
 S_Q(x)=(-1)^{\deg Q}Q(-x),\quad
 U(P,Q)=(x,S_Q(x))_A,\quad C(P,Q)=N_{A/F}S_Q(x).
\]
In a splitting field \(S_Q(x)\) is the product of \(x+y\) over roots \(y\)
of \(Q\), hence is nonzero. The product over \(Q\) gives the signed
characteristic polynomial evaluated at \(-x\). Removing the factor \(2x\)
from this evaluation gives the second argument in the local sign factor.
Thus `star_product` rewrites the sign as
\[
 \operatorname{kpStarSign}(g)=
 \frac{\prod_{P,Q\in s} U(P,Q)}{\prod_{P\in s}(x,2x)_A}\,(-1,R(g))_F.
\]
Here \(A,x\) in each denominator depend on \(P\).

## Two root fields

For \(B=F[X]/(Q)\) with root \(y\), `tensor_pair` proves
\[
 (-1,C(P,Q))_F\, U(P,Q)\, U(Q,P)
   =(N_{A/F}x,N_{B/F}y)_F.
\]
To see this, take the residue fields of \(T=A\otimes_F B\) at all maximal
ideals. Write \(X,Y\) for the images of \(x,y\) in \(T\). The product of
the residue field norms to \(A\) sends \(Y\) to \(N_{B/F}y\) viewed in
\(A\), and \(X+Y\) to \(S_Q(x)\). Indeed, into an algebraic closure of
\(A\), each \(A\)-algebra map from \(T\) factors uniquely through the
residue field at its kernel, which is maximal since \(T\) is Artinian.
These maps correspond to the \(F\)-embeddings of \(B\) by the tensor
product universal property. This proves the norm formulas by multiplying
over embeddings. Exchanging the factors gives the product \(S_P(y)\) to
\(B\) over the same residue fields.

In each such field write \(u,v\) for the images of \(X,Y\). The norm
formula and nonvanishing of \(S_Q(x)\) guarantee \(u+v\ne0\). Expanding
the Steinberg relation for \(u/(u+v)\) as in `KPDiagonalStarSign` gives
\[
 (-1,u+v)(u,u+v)(v,u+v)=(u,v).
\]
Multiply these identities and project the symbols to \(A\), \(B\) and
\(F\) using the norm formulas. The projection formula follows from
`hilbertNormResidueNorm` in degree two and `hilbertNormResidue_quadratic`,
as in `KPStarSignScaleRoots`. To use both towers, `symb` expresses the
symbol through solvability of \(a^2-u b^2=v\). On nonzero arguments it
agrees with the Hilbert symbol and its definition is independent of the
choice of local field structure on the residue field.

## Collecting the mixed terms

`factors_blocks` expresses \(s\) as the multiset union of the block
factor multisets \(s_i\). The denominators split immediately. In the
numerator, each pair of blocks \(i<j\) contributes both orders of the
symbols \(U(P,Q)\) with \(P\in s_i, Q\in s_j\). Meanwhile `discr_blocks`
splits \(R(g)\) into the internal discriminants and one product of
\(C(P,Q)\) for each \(i<j\), by grouping the unordered eigenvalue pairs.
`grid_pair` applies the two-field identity across the two multisets.
Since the product of root norms within a block equals its determinant,
bimultiplicativity combines the mixed terms into \((d_i,d_j)_F\).
This proves `star_blocks`, the sign identity needed in the power calculation.
