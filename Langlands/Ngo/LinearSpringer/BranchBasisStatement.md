# Branch coordinates for the linear Picard quotient

`BranchBasisStatement` formulates the group calculation in Ngô,
*Le lemme fondamental pour les algèbres de Lie* (2010), §3.6.2, p. 46.
Let \(P\) be monic of positive degree over \(k[[t]]\), with separable
generic polynomial. Write \(B\) for the spectral order, \(E\) for its
generic algebra and \(D=B^\flat\) for the integral closure of \(k[[t]]\)
in \(E\). Let \(C=\pi_0(\operatorname{Spec}D)\).

The assertion gives the inclusion of the images of \(B^\times\) and
\(D^\times\) in \(E^\times\), an isomorphism
\[
  v:E^\times/D^\times \simeq \mathbb Z^C
\]
and a surjection \(w:E^\times/B^\times\to\mathbb Z^C\) agreeing with
\(v\) on representatives. Its kernel is the image of \(D^\times\)
in \(E^\times/B^\times\). The target uses multiplicative notation
in Lean so that both maps are morphisms of multiplicative groups.

The quotient \(E^\times/D^\times\), written additively, has an integral
basis indexed by \(C\) with coordinates given by \(v\). Each branch has
a unique closed point. A representative in \(E^\times\) gives that
branch's basis vector exactly when it belongs to \(D\) and generates the
maximal ideal of the closed point. This characterizes the basis without
choosing an ordering of the branches or a uniformizer on each one.

This is the assertion about groups of points and their free abelian
quotient. Identifying the kernel with the points of a geometric neutral
component requires a separate connectedness argument. The algebraic
calculation here allows any field \(k\) and uses separability only on
the generic fibre.
