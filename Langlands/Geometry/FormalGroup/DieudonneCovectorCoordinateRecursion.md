# The coordinate recursion for primitive covectors

Let \(A\) be a finite-dimensional commutative and cocommutative
bialgebra over a perfect field \(k\) of characteristic \(p\). If \(x\)
is a primitive full Witt covector in \(A\), its entries satisfy
\[
x_{-(i+1)}=V_A(x_{-i})\qquad (i\geq 0),
\]
where \(V_A\) is coordinate Verschiebung. In particular, the zeroth
entry determines \(x\). The resulting map `coeffZeroEmbedding` is
an embedding of sets. Its image carries the addition induced by the
Witt polynomials.

Primitivity expresses the image under the iterated coproduct as a sum
of covectors in the individual tensor factors. Pairing its \(i\)th
entry against the tensor power of a functional \(\xi\) evaluates the
convolution power \(\xi^p\) on \(x_{-i}\). Compute the same pairing
using a sufficiently long common Witt window of the tensor factors.
Evaluation of a monomial factors by rows, so the resulting linear
functional on the Witt sum polynomials is invariant under cyclic row
rotation. The cyclic diagonal calculation identifies the pairing with
\(\xi(x_{-(i+1)})^p\). Finite-dimensional biduality and inverse
Frobenius give the formula.

The coordinate description is from Jean-Marc Fontaine,
*Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977),
Chapter II, §4.3 and Chapter III, §3.1.

## Pairing the defect of a lift

The cyclic diagonal calculation also works before imposing primitivity. Write $\iota_1,\iota_2$ for the two tensor inclusions and $[d]_0$ for the covector supported in entry zero with value $d$. Suppose $z_0=0$, $Vz$ is primitive and
$$\iota_1 z+\iota_2 z=\Delta z+[d]_0.$$
For a linear functional $\xi$ with $\xi(1)=0$, `tensorPair_pow_of_defect` gives
$$ (\xi^{p-1}\otimes\xi)(d)=\xi(z_{-1})^p,$$
where the left power uses convolution and `tensorPair` performs tensor evaluation followed by scalar multiplication.

To derive this identity, separate the last factor in the sum of the $p$ tensor copies of $z$. In the first $p-1$ factors, the difference between the sum and the iterated coproduct is killed by Verschiebung, so it is supported in entry zero. Its tensor evaluation vanishes because the last functional kills $1$. The last addition contributes the image of $d$ under the iterated coproduct in the first factor. The zero initial entry makes the relevant addition coordinatewise there by disjointness of the Witt windows. The cyclic calculation on the original sum gives the right-hand side.
