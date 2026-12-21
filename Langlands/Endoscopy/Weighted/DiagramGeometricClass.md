# The geometric class specified by a torus equation

`DiagramOrigin.GeometricPair` is the geometric part of the matching
equation for a fixed reference quotient \(\xi:T\to U\). In the notation of
`DiagramReference`, \(G\) plays the role of the Levi in Waldspurger,
*A propos du lemme fondamental pondéré tordu*, §5.4, p. 152, and \(H\)
the endoscopic group. Write \(d\) for the geometric twisted origin.
The condition is that \(\delta\) be conjugate to \(t(a)d\) and \(\gamma\)
to \(u(\xi(a))\) for the same geometric point \(a\) of \(T\), where \(t,u\)
are the two torus inclusions. Conjugation on the first side uses
`B.conj g x` for \(g^{-1}xg\). This condition concerns geometric points
and does not require the conjugating elements to be rational.

`DiagramGeometricClassStatement` assumes that the geometric centralizer
of \(\gamma\) is commutative. If \(\delta_0\) satisfies the equation, then
the solutions are exactly its geometric conjugates. This is the regular
case of the torus comparison in Waldspurger, *L'endoscopie tordue n'est
pas si tordue*, May 2006 manuscript, §3.4, p. 29. Indeed the two
conjugates of \(U\) in the centralizer coincide by commutativity and
self-centralization. The resulting Weyl action lifts through the fixed
group by `DiagramWeylComparison.lift`. The remaining difference is in
the image of \(1-\theta\) by `IsDiagramQuotient`, so it acts by twisted
conjugation.

Now fix an unramified diagram for \(\epsilon\) with torus map
\(\pi:S\to B\), inclusion \(s:S\to G\), coordinate \(e\) of \(\epsilon\)
and twisted point \(\eta\). Suppose \(\gamma\) is conjugate to the image
of \(c\in B\). The equation \(\pi(a)e=c\) has a geometric solution.
For **every** such solution we may take \(\delta_0=s(a)\eta\). For any
Galois action on the twisted space, the fixed solutions are then the
fixed points of that geometric class, even if \(\delta_0\) itself is
not fixed. This isolates the multiplicative calculation used for the
shifted exponential in §3.8 of the same manuscript, p. 37.
