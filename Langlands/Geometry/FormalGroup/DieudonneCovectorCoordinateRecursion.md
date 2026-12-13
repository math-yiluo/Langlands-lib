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
