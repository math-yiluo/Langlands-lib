# Grade kernels and displacements

This module derives a criterion for comparing relative indices from the action
on rational Lie lattices. Write \(A_v\) for the grade kernel at \(v\),
\(L_v(d)\) for the lattice of depth \(d\), and \(S_v(d)\) for its strict part.

`Displacement.mem_iff` identifies \(A_v\) inside the fixer by the condition
\[
  gX-X\in S_v(d)\qquad (X\in L_v(d))
\]
at every rational depth. This follows by applying the kernel description of
the leading map to the difference of the two lattice vectors.

`Displacement.mem_of_increase` starts with the same condition and vanishing
valuation height. It obtains the fixer condition using
`FixesRational.fixesRational`. The forward preservation of lattice bounds
follows by addition. For the reverse implication, `Displacement.exists_exact`
shows that if \(X\) misses \(L_v(d)\), it has an exact depth \(s<d\).
Take the minimum of \(d\), the finite valuations on a generating set of the
character lattice for the toral coordinate, and the finite root valuations
shifted by the root values at \(v\). The bounds on generators extend to the
whole character lattice by linearity. Since the minimum is below \(d\), some
coordinate attains it. If \(gX\) had depth at least \(d\), both \(gX\) and
\(gX-X\) would belong to \(S_v(s)\), contradicting exactness.

Suppose \(A_{v'}\) fixes \(v\). For \(Z\in L_{v'}(0)\), the map
\(\phi(g)=gZ-Z\) takes \(A_{v'}\) into \(S_{v'}(0)\).
`Displacement.relIndex_eq` assumes that on this group,
\(\phi(g)\in S_v(0)\) detects membership in \(A_v\), and that every
\(Y\in S_{v'}(0)\) is congruent to some \(\phi(g)\) modulo \(S_v(0)\).
The identity
\[
  \phi(b)-\phi(a)=a\phi(a^{-1}b)
\]
then identifies the two coset relations because \(a\) preserves \(S_v(0)\)
in both directions. The resulting bijection gives
\[
  [A_{v'}:A_{v'}\cap A_v]=[S_{v'}(0):S_{v'}(0)\cap S_v(0)]
\]
by equality of the natural cardinalities of the quotient sets.
