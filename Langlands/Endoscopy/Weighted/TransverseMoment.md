# A transverse first moment in local units

`TransverseMomentStatement` isolates the one-place calculation underlying
Halleck-Dubé, Lemma 16.22, especially pp. 161–163. It is a derived local
statement. It uses the local split center, before projection to a global
fixed space or multiplication by the degree of the place.

Let $F$ be a nonarchimedean local field of characteristic $p$ with residue
cardinality $q$. Use a finite unramified quotient and assume that $p$ is
prime to the orders of the quotient and the full Weyl group. Take a
normalized local Lie family with invariant Euclidean metric. The parameter
is integral regular, with a toral representative $Z$ whose Levi roots are
units. Outside the Levi, the values of a pair of opposite roots have order
one and all other roots are units. The chosen exceptional root has value
in $F$ of order one.

For any complex coefficient function on the rational classes, the claim is

$$
\frac{J_{M}^{L_i}}{\|h_i\|}=(1-q^{-1})J_M^M.
$$

Here $L_i$ is the smallest rational Levi containing the base Levi and the
chosen root, $h_i$ is its projected coroot, and the rightmost factor is
`HeightBlock.mass` for the very same class coefficients. The quotient on
the left is `LocalLieFamily.rootMoment`. The projected vector is nonzero
by `InvariantCut.corootPoint_ne_zero`.

The factor in the source comes from the shell of nonintegral parameters
in the inverse uniformizer lattice, of measure $q-1$ when the integer ring
has measure one. Multiplication by the discriminant factor $q^{-1}$ gives
$1-q^{-1}$. The classwise form retains the unweighted mass so that it also
applies to induced rows and linear combinations of classes. This file
states the scalar calculation and does not prove it.
