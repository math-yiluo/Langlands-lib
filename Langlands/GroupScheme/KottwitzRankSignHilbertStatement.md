# A local Hilbert symbol formula for the rank sign

`KottwitzRankSignHilbertStatement` is an internal comparison problem for
`KottwitzSignProductFormulaStatement`. It concerns one finite place $v$ of a
number field $F$ and a connected reductive group $G$ over $F_v$, with a
quasi-split inner-form presentation of model $Q$. The statement asks for a
formula for the sign defined by the difference of split ranks.

`IsKillingDiagonal` means that a basis of the full Lie algebra is orthogonal
for the Killing form, with the given diagonal. Take diagonals for $Q$ and
$G$ obtained by mapping lists $a,b$ of elements of $F$ into $F_v$. They need
only be diagonals over $F_v$. The hypothesis on the entries allows direct
use of `KTheory.finiteHilbertSymbol`. Write $c(x)=-x$ for nonzero $x$ and
$c(0)=1$. This ignores the radical in the Hilbert symbols. For $h$ the
quadratic Hilbert symbol at $v$, read as a sign, set

$$
H_h(a)=\prod_{i<j} h(c(a_i),c(a_j)).
$$

The assertion is

$$
(-1)^{r(Q)-r(G)}=H_h(a)H_h(b)
\prod_{i,j}h(c(a_i),c(b_j))\prod_j h(c(b_j),c(b_j)),
$$

where the exponent on the left uses the `splitRank` convention in
`kottwitzRankSign`. The right side is `KottwitzHilbert.relative`.

## Origin of the formula

This is a proposed local input for a proof by quadratic reciprocity. The
first two factors compare Hasse invariants of the negatives of the
nonsingular parts of the forms. By symmetry and bimultiplicativity the last
two factors cancel when the products of the two sets of coefficients have
the same square class.

The correction also makes the corresponding real formula transparent.
At a real place let $p,q$ count the positive entries of $a,b$ respectively.
Only pairs of negative arguments contribute a minus sign, so the exponent
is $\binom p2+\binom q2+pq+q$. This differs from
$(p-q)(p-q-1)/2$ by $2pq$ and hence has the parity of
$\lfloor(p-q)/2\rfloor$. This explains the choice of pairs from the real
sign in `KottwitzSignProductFormulaStatement`. Using one global diagonal
for each form would permit application of `KTheory.numberFieldHilbertProduct`
to every pair. The finite-place comparison itself is stated here without proof.
