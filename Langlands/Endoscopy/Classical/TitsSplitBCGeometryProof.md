# Rational Tits matrices, central cocharacters and Levi transport in types B and C

`Langlands.Endoscopy.ClassicalTits.BC.geometry` proves the full
[`BC.GeometryStatement`](TitsSplitBC.md) for every p-adic field $F$, both
split families $\mathrm{SO}_{2n+1}$ and $\mathrm{Sp}_{2n}$, and every rank
and standard flag. The argument works with the pinned matrices and cut
labels of the Library. The theorem `realizes` constructs the central
cocharacters, `exhausts` gives the converse, and `transport` uses the two
flags' realizations to identify the Levis under conjugation.

## Rational representatives

Write $Q$ for `SplitBC.gram` and $U_i(z)$ for `SplitBC.rootMatrix`.
By [the root matrix formulas](SplitBCRootProof.md), $U_i(z)$ has determinant
one and preserves $Q$. So does its transpose. Indeed $Q^2$ is $-I$ in
the symplectic case and $I$ in the odd orthogonal case, by multiplication
along the antidiagonal. Multiplying $U_i(z)^t Q=Q U_i(-z)$ on the left and
right by $Q$ therefore gives $Q U_i(z)^t=U_i(-z)Q$. Multiplication on the
left by $U_i(z)$ gives the required isometry, and transpose preserves the
determinant.

For each simple reflection the pinned matrix is thus a rational point, since
it is
$$U_i(1)\,U_i(-s)^t\,U_i(1).$$
Expanding the root polynomials gives the formula in `Simple.pinned` with
$s=1$ for adjacent reflections and the symplectic terminal reflection.
The terminal reflection of odd special orthogonal type has $s=2$, since its
opposite vector is twice the transpose. The middle index for this reflection
is fixed by reversal. By [`pinnedMatrix`](TitsPinningProof.md), the explicit
monomial matrix $N(a)$ of a signed permutation $a$ is a product of such
matrices. The component factor is the identity in both types. Taking the
product in the rational group proves `matrix_point`, including the empty
word case.

## Detecting the Levi by a single diagonal matrix

Write $T_x(t)$ for `torus` at a lattice vector $x$, and $H_c$ for the level
of a flag $c$. On every column $j$ the exponent of $T_{ax}(t)$ in row
`row (kind b) a j` equals the exponent of $T_x(t)$ at $j$. This follows from
the [column formulas](TitsMatrixProof.md) on the initial axes and their
partners. The odd middle exponent is zero. Therefore
$$N(a)T_x(t)=T_{ax}(t)N(a).$$

The level exponents are the negatives of the cut labels on the whole
matrix, by self-duality of the labels. Because the field has characteristic
zero, $2^i=2^j$ implies $i=j$ for integers $i,j$, by injectivity of the
map from $\mathbb Q$. Here $2$ belongs to the multiplicative group of the
field even at residue characteristic two. It follows that $x\mapsto T_x(2)$
is injective, by reading the first $n$ diagonal entries. Also a matrix
commutes with $T_{H_c}(2)$ precisely when its entries between unequal
labels vanish. By `SelfDualBlocks.mem_leviSubgroup_iff` this is precisely
membership in the standard Levi $M_c$ for a rational point (`mem_level`).

## Realizing the split central lattice

On the first $n$ positions, $H_c$ is nonnegative and weakly decreasing,
since the [cut labels](SplitBCParabolic.md) there are nonpositive and
weakly increasing. The level therefore pairs nonnegatively with $e_i-e_j$
and $e_i+e_j$ for $i<j$, and with the single-axis coroots. Together with
the trivial Galois action this gives `level_standard`.

For $x$ in the split central lattice, any equal pair of levels $H_{c,i}$
and $H_{c,j}$ with $i<j$ makes $e_i-e_j$ a Levi coroot, so $x_i=x_j$.
When $H_{c,i}=0$, the Levi coroot $e_i$ in symplectic type or $2e_i$ in
odd orthogonal type forces $x_i=0$. These facts extend to all columns.
The reflected columns have opposite exponents and the odd middle column
has exponent zero. Equality between an initial and a reflected level
exponent forces both to vanish, by nonnegativity on the initial axes.
Thus equal exponents of $H_c$ imply equal exponents of $x$
(`exponent_constant`).

Compose the homomorphism $t\mapsto(t^{x_i})_i$ with `SplitBC.diagonal`.
By [`SplitBC.torusStatement`](SplitBCTorusProof.md) the result takes values
in the group of rational points. Its matrix $T_x(t)$ is diagonal, hence
commutes with $T_{H_c}(2)$ and belongs to the Levi. For any $m\in M_c$,
a nonzero entry $m_{ij}$ forces equality of level exponents and therefore
of the corresponding entries of $T_x(t)$ on the diagonal. This gives
commutation with $m$ for every $t$, including $-1$. The frame reads the
underlying matrix faithfully and multiplicatively, so the matrix identities
give centrality in the actual Levi. This finishes `realizes`.

## Necessity of the split central lattice condition

Let $r$ be a positive Levi coroot and take its signed reflection $a$ from
[`Coroot.reflection`](TitsCentralLatticeProof.md). For any vector $y$ the
identity $y-ay=u r$ with $u(r\cdot r)=2(r\cdot y)$ shows that $ay=y$ if
and only if $r\cdot y=0$. In particular $aH_c=H_c$. Thus $N(a)$ commutes
with $T_{H_c}(2)$ and belongs to $M_c$.

If $x$ has a realization as in `Frame.Represents`, $T_x(2)$ commutes with
this element of $M_c$, since the connected component in this frame is the
whole group. The conjugation formula and invertibility of $N(a)$ give
$T_{ax}(2)=T_x(2)$, hence $ax=x$. This gives $r\cdot x=0$ for every
positive Levi coroot. The Galois generator acts trivially, completing
`exhausts`.

## Transport

Suppose $a$ carries the positive Levi coroots of $c$ onto those of $d$.
Reindexing the dot product gives $(ar)\cdot y=r\cdot(a^{-1}y)$. Consequently
$a^{-1}H_d$ is in the split central lattice of $c$, and $aH_c$ is in that
of $d$. The two `Realizes` hypotheses make their diagonal values central
in the respective Levis.

For $m\in M_c$, commutation with $T_{a^{-1}H_d}(2)$ gives commutation of
$N(a)mN(a)^{-1}$ with $T_{H_d}(2)$, hence membership in $M_d$. Conversely,
if this conjugate is in $M_d$, it commutes with $T_{aH_c}(2)$, forcing $m$
to commute with $T_{H_c}(2)$ and thus to lie in $M_c$. This gives the
required equality of Levis under conjugation. The frame uses the whole ambient group
for its connected component, `outside` is false, and the two extension bits are
false. The component and full Levi conditions of `Frame.Transport` follow.
