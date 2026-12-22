# Rational classes under simultaneous diagonalization

Fix two regular sets of toral coordinates \(X,Y\) for parameters
\(b,b'\) of one local Lie family. `LocalLieFamily.ClassMatch` relates
two rational Levi classes when their representatives can be
simultaneously diagonalized to \(X,Y\) after rational conjugation of
the second representative. `LocalLieFamily.exists_classEquiv` shows
that this relation is the graph of a bijection, provided there is
one pair of rational vectors simultaneously diagonalized to \(X,Y\).

Write \(x,y\) for such a pair. The partner of \(x\) is unique. Indeed,
the quotient of two diagonalizers of \(x\) fixes \(x\), so it fixes
\(y\) by equality of geometric isotropy groups. This forces both
choices for the second vector to agree.

Let \(g\) carry \(x\) to another rational vector with coordinates \(X\).
The transporter cocycle \(g^{-1}\sigma(g)\) fixes \(x\) for each
Galois element \(\sigma\). It therefore fixes \(y\) as well. Thus
\(g\cdot y\) descends to a rational vector. Composing the original
diagonalizer with \(g^{-1}\) gives simultaneous diagonalization of
the translated pair.

Every rational vector with coordinates \(X\) is geometrically
conjugate to the base vector of \(b\), by comparing their diagonalizers.
Its geometric transporter defines a rational class with a chosen
representative rationally conjugate to the vector. The same holds for
\(Y\). Consequently each class has a match, and uniqueness of the
partner gives uniqueness of the matched class. Simultaneous rational
conjugation makes the relation symmetric upon exchanging the two
parameters. The two choices of matches in opposite directions are
therefore inverse.
