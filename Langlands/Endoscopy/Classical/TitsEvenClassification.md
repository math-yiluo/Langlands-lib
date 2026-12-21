# Rational Levi transporters in even special orthogonal groups

`Langlands.Endoscopy.ClassicalTits.Even.classifies` proves `ClassifiesStatement`
from `TitsEven`. For any pair of standard flags, a rational element $g$ carries
the source Levi onto the target Levi exactly when its matrix in the split
coordinates is $N(a)X_b$, where $b$ belongs to the source Levi and $a$ is a
relative signed permutation with an even number of sign changes. The action
$a$ is unique. Here $N(a)$ is the prescribed `matrix .even K a`, and $X_z$
denotes the reading of a rational point $z$.

The argument below derives this classification from `Even.geometry` and the
matrix lemmas of `TitsEvenGeometryProof`. It uses the coroot conventions of
`TitsLevi` and the sorting argument of `TitsBCClassificationProof` for
permutations of paired coordinates. Write $L,M$ for the two Levi data, $x$
for the source level, and $e_i(x)$ for its exponents in the defining
representation. Reversing the coordinate $i$ to $\bar i$ negates $e_i$.

## Recovering the level from the central cocharacter

Suppose $g$ carries the source Levi onto the target. Dominance and descent
put $x$ in the split central lattice of $L$, so `Realizes` gives a rational
central cocharacter $c$ with reading $\operatorname{diag}(t^{e_i(x)})$.
Conjugation by $g$ gives a central cocharacter $d$ in the target Levi.

`central_square` shows that the square of every central target element has
diagonal reading. Indeed the weights $m,m-1,\ldots,0$ on the first $m+1$
coordinates define a rational diagonal element at $2$ by `Geometry.diag_point`.
The last weight vanishes, so the possible Galois sign change fixes the vector.
The diagonal element lies in every standard Levi by `Geometry.mem_iff`.
Distinct integer powers of $2$ remain distinct in the splitting field. Thus a
matrix commuting with this element has support only within opposite pairs.
On each pair it preserves the hyperbolic form. Isotropy forces the product of
the two entries in each column to vanish, and pairing the two columns gives
$1$. The block is diagonal or antidiagonal, so its square is diagonal.

Let $X=X_g$ and let $D(t)$ be the diagonal matrix $X_{d(t^2)}$. Then
$$
 X\operatorname{diag}(t^{2e_j(x)})=D(t)X.
$$
In `match_of_diagonal`, the determinant expansion gives a permutation $\sigma$
with $X_{\sigma(j),j}\ne0$ for all $j$. Set $f_i=e_{\sigma^{-1}(i)}(x)$.
At $t=2$, the diagonal entry $D(2)_{ii}$ equals $2^{2f_i}$, and the same
equation gives $f_i=e_j(x)$ whenever $X_{ij}\ne0$. Since opposite diagonal
entries of an isometry have product $1$, $f_{\bar i}=-f_i$.
`signed_transversal` sorts the matching within equal exponent classes.
Reversal takes the increasing matching to the increasing matching on opposite
classes, hence uniqueness makes it commute with reversal. Such a permutation
comes from a signed permutation $a$, giving $f=e(a x)$.

Using the same nonzero entries for arbitrary $t$ identifies $D(t)$ with the
torus of $a x+a x$. The cocharacter $t\mapsto d(t^2)$ is central in the
whole target Levi, including at $-1$. Thus `Exhausts` puts $a x+a x$ in the
target split central lattice. Its defining equations are linear over the
integers, so `center_half` gives $a x\in M.\mathrm{splitCenter}$.

## Choosing the positive representative and its parity

Among signed permutations with this value of $a x$, `positive_action`
maximizes $\langle a\rho,\rho\rangle$ for $\rho=(n,n-1,\ldots,1)$,
$n=m+1$. If $a$ takes a positive source Levi coroot $q$ to a negative one,
right composition by its reflection fixes the image of $x$ and strictly
increases the pairing. Indeed $\langle q,x\rangle=0$, $\langle q,q\rangle=2$,
$\langle q,\rho\rangle>0$ and $\langle a q,\rho\rangle<0$.

When all exponents of $x$ are nonzero, permute the rows of $X$ by the
coordinate permutation of $a$. The resulting isometry is block diagonal by
exponent. Its positive and negative blocks have inverse determinants. After
identifying their index sets by reversal, the transpose of the negative
block times the positive block is the identity by the form equation
(`det_blocks`). Since $\det X=1$, the permutation has sign $+1$, which
means that $a$ changes evenly many signs. When some exponent is zero,
dominance for the difference and sum coroots forces the last coordinate
of $x$ to vanish. In this case right composition by `swapLast` fixes $x$,
preserves the positive Levi coroots and toggles parity if needed.

For this choice of $a$, every positive target Levi coroot pulls back to a
source Levi coroot because it annihilates $a x$. Its pullback must be
positive by the choice of $a$. This gives an inclusion of the target
positive system in the image of the source one. Applying the construction
to $g^{-1}$ gives the reverse cardinal inequality and hence equality.

`unique_action` compares two signed permutations of equal parity with this
positive-system equality and the same image of $x$. Their quotient fixes $x$
and preserves positive Levi coroots. Dominance forces it to preserve the
remaining positive coroots as well, since those pair strictly positively
with $x$. `Pinning.sorted` makes this even signed permutation the identity.
Applying uniqueness to the two composites of $a$ with the source and target
Galois actions gives equivariance. The composites have equal parity, both
Galois actions preserve the respective positive systems, and $x$ and $a x$
are fixed in their respective split central lattices.

## Factoring the transporter

`Transport` supplies a rational representative $z$ with $X_z=N(a)$. In
$X=N(a)X_{z^{-1}g}$ the nonzero entries of the monomial matrix just permute
and rescale rows. Consequently the level matching condition on $X$ is exactly
block diagonality of $X_{z^{-1}g}$ by source exponent. By `Geometry.mem_iff`
this puts $z^{-1}g$ in the source Levi. Conversely right multiplication of a
transporter by such an element preserves transport, and faithfulness turns
the matrix factorization into a group factorization. Any such decomposition
forces the same exponent matching. A nonzero entry in each row then forces
the same image of $x$, so `unique_action` proves uniqueness of $a$.
