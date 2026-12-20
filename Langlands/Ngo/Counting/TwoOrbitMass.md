# The mass of a free orbit and a quotient orbit

In Example 8.1.15 of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, pp. 141–142, the smooth points of the chain form a torsor under
the geometric group \(P\). Its nodes form a torsor under the cocharacter
lattice. `TwoOrbitMassStatement` isolates the part of the calculation
that works for any commutative quotient \(c:P\to B\).

`TwoOrbits c r z` means that \(c\) is surjective and the maps
\(r:P\to M\), \(z:B\to M\) give a bijection \(P\sqcup B\to M\).
The action on the first summand is multiplication and on the second it
is multiplication via \(c\). The parametrizations choose origins for
the two torsors.

Let geometric Frobenius act by an automorphism \(\sigma\) of \(P\)
and a compatible permutation \(\tau\) of \(M\). Suppose
\(\tau(r(1))=r(s)\) and \(\tau(z(1))=z(d)\). Assume Lang surjectivity
on \(A=\ker c\), in the form that each element of \(A\) is
\(a\sigma(a)^{-1}\) for some \(a\in A\), and assume \(A^\sigma\)
finite.

The twisted groupoid is finite and has exactly two isomorphism classes.
The representative \(x\) over \(r(1)\) has twist \(s^{-1}\) and trivial
automorphism group. The representative \(y\) over \(z(1)\) has twist
projecting to \(d^{-1}\) and automorphism order \(|A^\sigma|\). The
inverses occur because twists take the Frobenius image back to the
chosen point. For any invariant weight \(w\) in a characteristic zero
field the mass is
\[
 w(x)+\frac{w(y)}{|A^\sigma|}.
\]

Indeed, after translating a point to its orbit origin, the twist there
is unique in the free orbit. In the other orbit the possible twists
differ by elements of \(A\). Lang surjectivity relates all those twists
by arrows, with the fixed subgroup as stabilizer. This module states
the calculation independently of the geometry of the two strata.
