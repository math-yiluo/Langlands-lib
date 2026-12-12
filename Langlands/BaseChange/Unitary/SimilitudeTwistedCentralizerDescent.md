# Descent of the commutant of an ordered norm

Let \(E/F\) be a finite cyclic extension with generator \(\sigma\) and degree
\(l\). Let \(A\) be an \(E\)-algebra with a \(\sigma\)-semilinear \(F\)-algebra
automorphism \(\tau\) such that \(\tau^l=1\). For \(y\in A^\times\), put
\[
N=y\,\tau(y)\cdots\tau^{l-1}(y),\qquad \alpha=\operatorname{Int}(y)\circ\tau.
\]
Then \(\alpha(N)=N\), and the map \(r\otimes x\mapsto r x\) identifies
\(E\otimes_F A^\alpha\) with the commutant of \(N\) in \(A\).

This is the cyclic fixed-algebra construction behind the comparison of
twisted centralizers and centralizers of regular norms in Clozel, *Duke
Mathematical Journal* **61** (1990), §6.2, pp. 285–287. The statement is
derived by applying `cyclicFixedAlgEquiv` to the commutant of \(N\), where
the action of \(\alpha\) has period dividing \(l\) because
\(\alpha^l=\operatorname{Int}(N)\). This algebra identity works for
arbitrary \(E\)-algebras, including the division algebra case.
