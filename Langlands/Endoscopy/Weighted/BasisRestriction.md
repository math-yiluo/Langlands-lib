# Restricting the signed root basis formula

The four clauses of `BasisRestrictionStatement` isolate the finite calculation
relating two formulas in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1. II.3.2, pp. 281–282 expresses a deformation
coefficient as a sum over root bases. II.1.7 (9)–(11), pp. 202–203 compares
the coefficients on a smaller center with those of the induced orbits.
Here the determinant sum is `LeviSpaces.inducedCoefficient`, as in
`LeviRegrouping`. The identities below are derived statements in Euclidean
coordinates.

## Signed bases

Take the root vectors $x_i$ of a finite indexed list in a Euclidean space,
with associated integral characters $\chi_i$. In the application the inner
product identifies a root with its vector, and $\rho_i=c_i x_i$ for a real
scalar $c_i$. For a subspace $U$ of dimension $n$, `Index` consists of the
$n$-element subsets of indices giving a basis of $U$. `basisSum` uses one
ordering per subset, the Gram volume of the $\rho_i$ in that ordering and
the product of the signs of $\langle x_i,\rho_i\rangle$. Its hypothesis
requires the corresponding characters to be permitted for the specified
logarithmic germ space. Root indexing, including the choice of signs of
roots in the list, is supplied externally.

Write $z_i=c_i\log |\chi_i(a)-\chi_i(a)^{-1}|_F$, with the conventions of
`LogGerm.monomial`. `SignedBasisStatement` identifies the value at $a$ with
`onFlat U x z`. This restricts the weights to vectors in $U$ by zeroing
all other weights, then takes the ordered sum

$$
 M_n(x,z)=\frac1{n!}\sum_{f:[n]\to\Omega}
   \operatorname{vol}(x\circ f)\prod_j z_{f(j)}.
$$

Only independent tuples contribute. The factor $1/n!$ accounts for all
orderings, and the product of the $c_i$ supplies the absolute volume
scaling together with the sign. A zero $\rho_i$ kills that term. The empty
basis has coefficient one.

## Projection and grouping

Fix $L\le R$, put $V_B=\mathfrak a_M^B$ (`D.relative B`), and now set
$n=\dim V_R-\dim V_L$. `HasFlats` requires the vectors to lie in $V_R$
and every independent tuple of length $n$ to span some $V_B$ with $B\le R$.
For orthogonal projection $p$ onto $V_L^\perp$, `ProjectionStatement` gives

$$
 \sum_B d_M^R(L,B)\,\mathrm{onFlat}(V_B,x,z)=M_n(p x,z).
$$

The determinant of addition is zero unless $V_L$ and $V_B$ are complementary
in $V_R$. On a complementary pair it converts the volume on $V_B$ into the
projected volume, as seen by adjoining an orthonormal basis of $V_L$.
`GroupStatement` expresses $M_n(y\circ q,z)$ as $M_n(y,q_*z)$ with weights
summed along the fibers of any map $q$.

In `RestrictionStatement` the projected roots satisfy $p x_i=y_{q(i)}$.
For nonzero restrictions the character values must agree at the two points
$a,b$. The induced vector condition is

$$
 d_j y_j=\sum_{q(i)=j}p(c_i x_i).
$$

The resulting coefficient is `onFlat` for $V_R\cap V_L^\perp$, the list
$y$ and weights from $d,\psi,b$. Zero projected vectors contribute nothing
to a positive degree tuple containing them. The identity applies pointwise,
including at totalized logarithms. It assumes the vector condition from the
induction calculation of II.1.7 (11). Realizing that condition for orbital
generators, identifying the actual root lists and passing to limits in the
weighted integrals are separate mathematical inputs.
