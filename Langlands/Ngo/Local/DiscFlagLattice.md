# Residue conditions and independent directions on the disc

`Langlands.Ngo.Local.DiscFlagLatticeStatement` is a linear algebra lemma
for the fixed flag dimension problem in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.7, pp. 46–47. The residue condition models the
Borel Lie subspace, and the common factor $t^h$ allows for clearing poles
in a finite family of tangent directions.

Let $K$ be a field, $O=K[[t]]$ and $W\subset K^n$ a subspace of
codimension $N$. Let $I\subset O^n$ be the inverse image of $W$ under
coordinatewise reduction. Fix $h\ge 0$ and an $O$-submodule $U$ of
$O^n$ containing $t^h I$.

There exist square matrices $P,L$ of size $n$ over $O$ with $P$ injective
on columns, image $U$, and $PL$ of image exactly $t^h I$. Moreover

$$\det(PL)\sim t^{hn+N},$$

where $\sim$ denotes equality up to a unit of $O$. For every $K$-linear
map $v:K^s\to O^n$ with image in $U$ and with $v(a)\in t^h I$ implying
$a=0$, one has

$$s\le \dim_K(O^n/L O^n).$$

These matrices and the direction bound allow the index estimate of
`DiscFlagIndexStatement` to be used without prescribing a basis of $U$.
The pairing conditions for that estimate are separate hypotheses.
