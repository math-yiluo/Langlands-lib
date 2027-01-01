# Proof of the weight chamber translation estimate

`Langlands.GeneralLinear.BlockShape.weightRay` first checks that the
entrywise limits in `Decays` can be tested after applying a topological
embedding. Matrix powers commute with the map. The equations defining
block diagonality are reflected by injectivity. Applying this argument
also to the inverse gives the two `PowerChamber` equivalences.

Write $r=\pi^k$ and $a_i=r^{2w_i}$. The central block scalar $A$ of the
$a_i$ commutes with a Levi element $x$. Thus in row block $i$ the
entries of $b^\ell(Ax)^\ell$ are the entries of
$((ba_i)x)^\ell$. These tend to zero if
$\|ba_i\|\|x\|<1$, using the matrix operator norm and continuity of
each entry. The same argument applies to the inverse.

For $i<j$ the two exponents $s$ in the separating scalars $b=r^s$ are
$1-2w_i$ and $-1-2w_j$. Strict decrease gives
$s+2w_i\ge 1$ and $-s-2w_j\ge 1$ for both choices. For $k>0$ this bounds
both relevant scalar norms by $\|r\|$. Compactness gives uniform bounds
for $\|x\|$ and $\|x^{-1}\|$, so eventually both products with
$\|\pi^k\|$ are less than one. Finally, the homomorphism law for
`blockScalar` and commutation of integer powers identify $A$ with the
$k$-th power of the stated central element.
