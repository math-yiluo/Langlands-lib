# From the centralizer Weyl group to the reference torus

In §5.2, p. 149 of *A propos du lemme fondamental pondéré tordu*,
Waldspurger uses the inclusion of the Weyl group of \(\bar M\) in the
twist-fixed Weyl group of \(M\), then chooses lifts of the same action
in two simply connected groups. `DiagramWeylMoveStatement` isolates the
geometric assertion on the original group side of this construction.

Take a characteristic-zero nonarchimedean local field \(F\) and an
unramified diagram \(Q\) with reference data \(D\). Work over the
separable closure. `DiagramReference.HasPinning` asks for a split pinning
of \(G\) with torus identified with \(T\) through its given inclusion,
and an automorphism of that pinning inducing \(\theta\).

Write \(W\subset S\) for the neutral fixed torus in the diagram and
\(c:S\to T\) for the identification induced by \(g_0\).
Suppose \(x\) in the connected centralizer of \(\eta\) normalizes \(W\)
with action \(a\). Independently, let \(b\) be any geometric normalizer
action on the reference endoscopic torus \(U\) in \(H\).
The statement gives a `DiagramWeylMove` with actions \(a,b\) and an
action \(w\) on \(T\) with the following properties.

* The image of \(x\) conjugated by the image of \(g_0\), called
  `Q.inReference x`, normalizes \(T\) with action \(w\).
* On \(W\) we have \(w c=c a\), with the inclusion \(W\to S\) understood.
* There is a representative in the simply connected derived cover \(C\)
  of \(J=(G^\theta)^\circ\) that normalizes the geometric points of its
  reference maximal torus \(R\) and induces \(w\) on \(T\).

The first property specifies the extension of the action on \(W\).
Indeed, \(S=Z_G(W)\), so \(x\) normalizes \(S\). Its action there commutes
with the action of \(\eta\), which \(c\) transports to \(\theta_T\).
The lifting assertion for a pinned automorphism then supplies a
representative in \(J\). The center of \(J\) centralizes \(c(W)\) and
therefore lies in \(T\). Thus one may lift modulo this center to \(C\)
without changing the action. The inverse image of \(T\) in \(C\) is
\(R\) on geometric points. Indeed \(R\) maps into \(T\) by the reference
Weyl comparison, and the commutator of an element in this inverse image
with \(R\) takes values in a finite central kernel. It is constant by
connectedness, hence trivial, and \(R\) is self-centralizing.

The choice of integral representatives of these actions is treated
separately in `DiagramIntegralWeylStatement`.
