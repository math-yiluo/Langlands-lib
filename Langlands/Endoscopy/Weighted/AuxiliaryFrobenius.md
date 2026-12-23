# Regular toral vectors with prescribed Frobenius action

Let \(K/k\) be an extension of finite fields and let \(w\) act on the
character lattice. Suppose \(w^{[K:k]}=1\), the ambient Weyl order is
invertible in \(k\), and \(|k|\) exceeds the number of ambient roots.
`exists_regular_frobenius` produces a \(K\)-valued toral vector \(X\)
nonzero on every ambient root with
\[
 X(\chi)^{|k|}=X(w^{-1}\chi).
\]
This is the regularity step for the twisted torus at the auxiliary
split place of HD §16.6.2.

For a \(k\)-automorphism \(\sigma\) of \(K\), `toralTwist` sends \(X\)
to \(\sigma\circ X\circ w\). Suppose \(w^m=1\) for \(m\) the order of
\(\sigma\). This semilinear operator has \(m\)-th power one. A primitive
element of \(K/k\) has distinct images under the first \(m\) powers
of \(\sigma\), since agreement there implies agreement on the whole
algebra. Hence `span_cyclicSemilinear_fixed_eq_top` gives a spanning set
of fixed vectors over \(K\).

For each root some fixed vector is nonzero on that root. Otherwise
the entire span vanishes there, contradicting the split regular vector
of `InfinityCartan.nonempty` over \(K\). To achieve all nonvanishings
at once, apply the line argument of `finiteFieldAvoidance` with scalars
restricted to \(k\). If \(X\) works on the roots already treated and
\(Y\) works on the next root, use \(Y+tX\) with \(t\in k\), still fixed.
At a root where \(X\) vanishes, \(Y\) suffices if the root is required.
Each other root excludes at most one scalar, obtained by pulling the
bad ratio back along \(k\hookrightarrow K\) when possible. Assigning an
arbitrary scalar when the ratio has no preimage still leaves a choice
by the cardinality bound. Finally `arithmetic_order` gives \(m=[K:k]\)
for the arithmetic Frobenius.
