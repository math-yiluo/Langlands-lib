# Rational Levi and Borel pair transporters for unitary groups

`Langlands.Endoscopy.ClassicalTits.Unitary.classification` proves
[`ClassificationStatement`](TitsUnitaryBased.md) for every quadratic extension
$E/F$ of the given $p$-adic fields, in both matrix sizes $r=2n$ and $2n+1$.
For cuts $c,d$ let $M_c,M_d$ be the standard rational Levis. A rational
unitary matrix $g$ carries $M_c$ onto $M_d$ exactly when it has the form

$$g=N(a)m,\qquad m\in M_c,$$

for a unique based relative action $a$. For transport of the upper triangular
and diagonal pair the same equivalence holds with $m$ diagonal. The prescribed
matrix $N(a)$ itself gives a rational transporter of the pairs for every such
$a$. These are the three clauses of [`Frame.WeylRange`](TitsBased.md).

The conventions are those of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.7, pp. 23–24, and Appendix A.3, p. 142 (`agikms-2410-13504-v3-pdf`).
The proof adapts the matrix argument of
[`TitsBCClassificationProof`](TitsBCClassificationProof.md) to the signed
antidiagonal form over $E$ and the full type A coordinate set. The helper
lemmas below are in `Unitary.Transporter` unless otherwise indicated.

## The order on each block

Write $i^*=r-1-i$ and $l_c(i)=\mathrm{cutLabel}(b,c,i)$, with indices
starting at zero. The labels are nondecreasing and $l_c(i^*)=-l_c(i)$.
By `mem`, membership in $M_c$ among unitary matrices is equivalent to
vanishing between distinct labels. The connected subgroup in the frame is
the whole group.

The positive Levi coroots are $e_i-e_j$ with $i<j$ and $l_c(i)=l_c(j)$
by evaluation on the level $-l_c$ (`pos_iff`). A valid type A action has
no flips. If it is relative, its permutation is increasing on each block,
since the image of each of these coroots pairs positively with the strictly
decreasing height vector (`relative_order`). Conversely, suppose a permutation
$Q$ matches the two partitions, is increasing on each source block and
commutes with reversal. Its action commutes with negative reversal on the
lattice. It maps positive Levi coroots onto positive Levi coroots, since the
inverse on each matched block is increasing too (`relative_of_order`).

## Testing adjacent positions over the base field

For $j=i+1$ in the same block, let $x=1+E_{ij}$ and $y=1+E_{j^*,i^*}$.
The pinned twist interchanges them by `upperTwist_adjacentUnit`. Both are
upper unitriangular, and each stays within the label blocks by self-duality.
`symmetric_word` proves

$$x y^2 x = y x^2 y.$$

Indeed, writing $X=x-1$ and $Y=y-1$, the products $X^2,Y^2,XYX,YXY$
vanish by the matrix unit multiplication rule. Both expansions give
$1+2X+2Y+2XY+2YX$. Thus $xy^2x$ is fixed by the twist and belongs to the
rational Levi. Its $(i,j)$ entry is $2$ if the positions are distinct and
$4$ if they coincide, by addition of first superdiagonal entries. These are
nonzero in characteristic zero. This proves `step` even when the two simple
roots are neighbors at the middle of an odd-dimensional space. As each label
fiber is an interval, `chain` extends any transitive test on adjacent
positions to all ordered pairs in the fiber.

## Recovering the partition from the matrix of a transporter

For integral weights $s(i^*)=-s(i)$, the diagonal matrix with entries
$2^{s(i)}$ is fixed by the twist (`torus`). The weights $i-i^*$ give a
point with distinct entries (`regular`), using `BC.Transporter.pow_inj`
over $E$. This point belongs to every Levi. A matrix commuting with the
Levi must therefore be diagonal. Commuting also with the elements from
`step` equates successive diagonal entries in each block. This gives
`central_diag`.

Let $Z_c=\operatorname{diag}(2^{l_c(i)})$. It commutes with $M_c$.
For $gM_cg^{-1}=M_d$, write
$gZ_cg^{-1}=\operatorname{diag}(f)$ and
$g^{-1}Z_dg=\operatorname{diag}(t)$. By the preceding argument, $f$ is
constant on target blocks and $t$ on source blocks. Comparing entries in the
intertwining equations for $g$ and $g^{-1}$ gives, in particular,

$$g_{ix}\ne0\quad\Longrightarrow\quad
f(i)=2^{l_c(x)},\qquad t(x)=2^{l_d(i)}.$$

Consequently for any two nonzero entries $g_{ix},g_{jy}$ one has
$l_c(x)=l_c(y)$ if and only if $l_d(i)=l_d(j)$. Moreover `glTwist_entry`
implies $(g^{-1})_{x^*,i^*}\ne0$ when $g_{ix}\ne0$ (`mirror`). The inverse
intertwining equation gives $t(x^*)=2^{l_d(i^*)}$. Thus if also
$g_{j,x^*}\ne0$, then $l_d(j)=-l_d(i)$. These two conclusions form `support`.

## Sorting, factorization and uniqueness

A nonzero summand of the determinant supplies a permutation $P$ with
$g_{P(i),i}\ne0$ for every $i$ (`transversal`). By `support`, it matches
whole blocks. `BC.Transporter.sort` gives a permutation $Q$ increasing within
each source block with $l_d(Qi)=l_d(Pi)$. These conditions determine $Q$
uniquely by `BC.Transporter.ordered_unique`. The opposite-label property
ensures that reversing both sets of indices gives the same sorted map, so
$Q$ commutes with reversal by `BC.Transporter.ordered_rev`.

Take $a$ with permutation $Q$ and all flips false. It is relative by the
order criterion. [`Unitary.transport`](TitsUnitaryProof.md) supplies a rational
Levi transporter $z$ with matrix $N(a)$. By `Unitary.matrix_eq_lift` and
`QuasiSplitUnitary.lift_entry` its only nonzero entry in column $i$ is in
row $Qi$. Set $m=z^{-1}g$. A nonzero $m_{ij}$ gives $g_{Qi,j}\ne0$.
Comparison with $g_{P(i),i}$ forces $l_c(i)=l_c(j)$, hence $m\in M_c$.
For any other factorization with relative permutation $R$, choose $j$ with
$Pj=Ri$. Then $g_{Ri,j}\ne0$ forces the other Levi factor to have nonzero
$(i,j)$ entry. Thus $l_c(i)=l_c(j)$ and $l_d(Ri)=l_d(Qi)$. Since $R$ is
increasing on source blocks it equals $Q$. This proves uniqueness in
`classify`. Conversely right multiplication by an element of $M_c$ preserves
Levi transport (`carries_mul`).

## The diagonal factor

If $g$ transports the pairs, it takes the regular point above to a diagonal
matrix. The intertwining equation and distinctness of the entries force
row $P(i)$ to vanish away from column $i$ (`along_of_based`). For such a
monomial matrix, `Along.conj` shows that conjugation preserves and reflects
vanishing after permuting both indices by $P$. Applied to `step`, upper
triangularity of its conjugate forces $P(i)<P(i+1)$ within each block.
Hence $P=Q$ and $m$ is diagonal.

Conversely an ordered monomial Levi transporter matches the two pairs
(`based_of_ordered`). Diagonality is invariant under permuting the indices,
and upper triangularity needs checking only within the blocks, where order
is preserved and reflected. This applies both to $N(a)$ and to its product
on the right with a diagonal Levi element. Uniqueness for these factorizations
follows from the Levi case, completing `weylRange`.
