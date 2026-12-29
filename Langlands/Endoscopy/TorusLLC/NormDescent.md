# Descent through the closed commutator

Let \(G\) be a topological group, \(U\) an open subgroup and \(q:U\to A\)
a continuous homomorphism to an abelian group with topology. Suppose
an abstract homomorphism \(f:G\to C\) to an abelian group restricts on
\(U\) to \(\beta\circ q\). Let \(N:A\to A\) be a continuous endomorphism.
Assume that \(Nq\) kills \(U\cap\overline{[G,G]}\), that \(\beta\) sends
\(\ker N\) into \(C[d]\), and that \(A\) has small \(d\)-th roots in
the sense of `LocalField.HasSmallRoots`. Then `normDescent` factors
\(f\) through the topological abelianization as a group homomorphism.
This criterion allows \(C\) to be an abstract coinvariant group.

For \(z\) sufficiently close to the identity in \(U\cap\overline{[G,G]}\)
write \(q(z)=a^d\) with \(a\) small enough that \(N(a)^d=1\) forces
\(N(a)=1\). This is possible by continuity of \(N\) and both parts of
the small roots condition. Now \(f(z)=\beta(a)^d=1\).
For any \(x\) in the closed commutator there exists \(y\in[G,G]\)
such that \(y/x\) lies in that neighborhood, since \(U\) is open.
As \(f(y)=1\), also \(f(x)=1\). The quotient lift is therefore defined.
