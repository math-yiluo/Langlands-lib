# Transporters for split symplectic and odd special orthogonal groups

`Langlands.Endoscopy.ClassicalTits.BC.classification` proves
`BC.ClassificationStatement` of [TitsBased](TitsBased.md). The two descriptions
of a Weyl class in AGIKMS §1.7, pp. 23–24, use the source Levi on the right
and, for transport of Borel pairs, its torus. Here the proof works directly
with matrices over any of the given $p$-adic fields and with arbitrary cuts
$c,d$ in rank $n$.

Write $M_c,M_d$ for the standard Levi subgroups and $N(a)$ for the prescribed
matrix of a signed permutation $a$. If $g$ carries $M_c$ onto $M_d$, then

$$g=N(a)m,\qquad m\in M_c,$$

for a unique allowed $a$ carrying the source positive Levi coroots onto the
target ones. For transport of Borel pairs the same description holds with
$m$ diagonal. Both converses hold, and each such $N(a)$ itself gives a
rational transporter of Borel pairs. The lemmas below are in `BC.Transporter`.

## Coroots and the order within a block

Number the coordinates in their matrix order, write $\bar i$ for reversal,
and let $e_i(x)$ be the exponent at coordinate $i$ of a cocharacter $x$.
Thus $e_{\bar i}=-e_i$. The label $l_c(i)=-e_i(\mathrm{level}_c)$ agrees
with `cutLabel` by `lab_eq`. It is nondecreasing and changes sign under
reversal. The entries of an element of $M_c$ vanish between distinct label
fibers, and this condition characterizes membership among group elements.

`Tests i j r` means that $r\cdot x>0$ exactly when $e_i(x)>e_j(x)$ for
all $x$. Only the sign matters, so the factors of two on a single axis in
types B and C cause no ambiguity. Each positive coroot has a testing pair,
and each $i<j$ tests a positive coroot (`coroot_pair`, `pair_coroot`). These
are the difference, sum and single-axis cases, including the middle coordinate
in odd dimension. For a coroot of either sign, evaluation at the strictly
decreasing exponents of $(n,n-1,\ldots,1)$ detects positivity. Evaluation at
the level and its negative detects vanishing. Thus `Tests.mem` gives

$$r\in\mathrm{pos}_c\quad\Longleftrightarrow\quad
  i<j\ \text{ and }\ l_c(i)=l_c(j).$$

The tests are equivariant for the signed action on coroots and the induced
permutation $Q$ of coordinates. Consequently a relative action identifies
the two partitions into label fibers and is increasing on each source fiber
(`relative_order`, `relative_labels`, `relative_inverse`). Conversely, these
conditions give the two inclusions for the positive Levi coroot sets by
applying the tests to $Q$ and its inverse (`relative_of_order`). The split
action on the lattice is trivial, and `Allows` imposes no further condition
in these two families.

## Recovering the partition from a transporter

For integral weights $s$ with $s(\bar i)=-s(i)$, `torus` constructs the
diagonal point with entries $2^{s(i)}$. These powers distinguish integers
by injectivity of the rational embedding, including when $p=2$. Taking the
strictly decreasing exponents above gives a point with distinct diagonal
entries in every Levi. Commutation with this point forces a matrix to be
diagonal.

For consecutive $i,j$ with $l_c(i)=l_c(j)$, `step` supplies an upper
triangular point of $M_c$ with nonzero $(i,j)$ entry. The proof uses a simple
root matrix at parameter one and its reflected entry. Self-duality keeps the
reflected entry in a block, as well as the extra quadratic term for the odd
orthogonal end root. A diagonal matrix commuting with this point has equal
entries at $i,j$. Each fiber is an interval, so `chain` propagates equality
throughout it. This proves `central_diag` for every group element commuting
with $M_c$.

Set $Z_c=\operatorname{diag}(2^{l_c(i)})$. It commutes with $M_c$, so
$gZ_cg^{-1}=\operatorname{diag}(f)$ with $f$ constant on each target fiber.
Likewise $g^{-1}Z_dg=\operatorname{diag}(t)$ with $t$ constant on each
source fiber. Comparing entries in the two intertwining equations gives

$$g_{ix}\ne0\quad\Longrightarrow\quad
 f(i)=2^{l_c(x)},\qquad t(x)=2^{l_d(i)}.$$

Hence for any two nonzero entries $g_{ix},g_{jy}$ we have
$l_c(x)=l_c(y)$ if and only if $l_d(i)=l_d(j)$. Also
$t(x)t(\bar x)=1$ by preservation of the form, so when $y=\bar x$ the
target labels are opposite. These are the two assertions of `support`.

## Sorting and factoring

A nonzero determinant summand gives a permutation $P$ with
$g_{P(i),i}\ne0$ for every $i$ (`transversal`). By `support`, $P$ matches
whole fibers. Replace its restriction on each source fiber by the increasing
bijection to the same target fiber, using their finite order enumerations.
This gives $Q$ with $l_d(Qi)=l_d(Pi)$ (`sort`). Such a permutation is unique
because each successive element of a fiber must map to the next element of
its image (`ordered_unique`). Reversing on both sides gives another increasing
bijection with the same target labels, so $Q\bar i=\overline{Qi}$.

A permutation commuting with reversal permutes the two-element pairs with a
choice of orientation and fixes the possible unique middle coordinate. This
recovers a unique signed permutation $a$ (`signed_of_rev`, `signed_injective`).
By the order criterion it is relative. Take the rational lift $z$ with matrix
$N(a)$ constructed below. Then $m=z^{-1}g$ lies in $M_c$. Indeed, a nonzero
entry $m_{ij}$ gives $g_{Q(i),j}\ne0$, and comparison with $g_{P(i),i}$
forces $l_c(i)=l_c(j)$. Any other factorization with a relative action and a
source Levi factor must send each source fiber to the same target fiber, as
seen by reading the entries along $P$ in that product. Its coordinate
permutation is increasing there, hence equals $Q$. This proves uniqueness in
`classify`. Right multiplication by a source Levi element preserves transport,
which gives the converse.

## The Borel pair and the prescribed lift

If $g$ transports the Borel pair, it conjugates the point with distinct
diagonal entries to a diagonal point. The intertwining equation now forces
each row of $g$ to have its only nonzero entry on the transversal
(`along_of_based`). Monomial conjugation preserves and reflects vanishing
of entries after permuting the indices (`Along.conj`). Applying this to the
upper triangular points from `step` forces $P(i)<P(j)$ for each consecutive
pair in a fiber. Thus $P=Q$ and $z^{-1}g$ is diagonal. Conversely an ordered
monomial transporter preserves and reflects upper triangularity within each
block and diagonality everywhere (`based_of_ordered`). This applies also
after right multiplication by a diagonal Levi element.

Finally `rational` verifies the lift used in these arguments. The column
coefficients $u_i$ of $N(a)$ are nonzero and satisfy

$$u_i u_{\bar i} J_{Q(i),\overline{Q(i)}}=J_{i,\bar i}$$

for the antidiagonal Gram matrix $J$ (`paired_coeff`). This gives the
isometry equation. In odd dimension, reindex by $(\mathrm{Fin}\ n\times
\mathrm{Bool})\sqcup\{*\}$. The pair permutation contributes its sign twice
and each flip one transposition. The paired coefficients cancel in the
product, leaving the middle coefficient $(-1)^{\#\mathrm{flips}}$, equal to
the permutation sign. Therefore the determinant is one (`det_odd`). For
relative $a$, the partition criterion and `Along.conj` show that the lift
carries $M_c$ onto $M_d$ (`carries_matrix`). This supplies `transport`, and
`weylRange` combines the factorizations and their converses to conclude.
