# The zero face of an A₄ chain

`Langlands.LinearAlgebra.TypeA4RootFaceStatement` takes a finite reduced
symmetric root datum with finite free character module and four roots with
Cartan matrix \(A_4\). It gives a simple base and an integral character
functional nonnegative on that base. Its zero roots are exactly those in
the rational span of the chain, and its zero simple roots are the four
original roots. `typeA4RootFace` proves the statement in every universe.

For a root in the rational span of the chain, let \(v\) be its four
pairings with the chain coroots and let \(C\) be the \(A_4\) Cartan matrix.
The adjugate of \(C\) applied to \(v\) gives five times the chain
coordinates. The diagonal pairing of the root with its own coroot is
\(2\), so \(v^{\mathsf T}\operatorname{adj}(C)v=10\). Every entry of \(v\)
is an integer between \(-2\) and \(2\). Checking these finite possibilities
shows that the chain coordinates are the signed indicator vector of a
nonempty interval. This gives `root_eq_signed_interval_of_mem_rational_span_A4`.

In the quotient of the rational character space by the chain span, the
finitely many roots outside the span have nonzero images. A single
rational functional avoids all their kernels. Clearing denominators on an
integral basis gives an integral functional \(g\) with the required zero
roots. A second integral functional \(f\) takes the value \(5\) on each
chain root. On roots in the span its values are the signed lengths of the
corresponding intervals multiplied by \(5\). The sum of \(f\) and a
sufficiently large positive multiple of \(g\) is regular, and the positive
roots it defines have nonnegative \(g\)-value.

Each chain root is positive for the resulting base. If it were not
simple, it would be a sum of two positive roots. Both would have
\(g\)-value zero and \(f\)-value at least \(5\), whereas their sum has
\(f\)-value \(5\). The independence of the simple roots after
rationalization gives precisely the chain as the zero simple roots.

This provides a root-datum proof of the choice of simple base in the
argument of Platonov and Rapinchuk, *Algebraic Groups and Number Theory*
(1994), §6.8, Proposition 6.25, printed pp. 394–395.
