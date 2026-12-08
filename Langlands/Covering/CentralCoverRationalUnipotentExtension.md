# Measurable extension from lifted rational translates

Let \(\Gamma\) be a countable subgroup of a topological group \(H\)
with its Borel measurable structure, and let \(N\) be a closed subgroup.
Suppose \(\sigma:\Gamma\to E\) and \(j:N\to E\) are homomorphisms to a
topological group, with \(j\) continuous and the two maps equal on
\(\Gamma\cap N\). For a continuous function \(\Phi:E\to\mathbb C\)
and \(e\in E\), `rationalUnipotentExtension` gives a measurable
function \(\psi:H\to\mathbb C\) satisfying
\[
\psi(a n) = \Phi(\sigma(a)j(n)e)
\qquad(a\in\Gamma,\ n\in N).
\]
If \(\Phi\) is fixed by left translation by \(\sigma(a)\), then \(\psi\)
is fixed by left translation by \(a\).

On each closed translate \(aN\), multiply by \(a^{-1}\) to recover the
second factor and evaluate \(\Phi\) using \(j\). Two representations
\(a n=b m\) satisfy \(b^{-1}a=mn^{-1}\) in the intersection of the
two subgroups. The agreement of the homomorphisms there identifies the
two evaluations. `measurable_iUnionLift` combines the continuous
functions on the countably many translates, and the proof extends the
combined function by zero. The union is invariant under left
multiplication by \(\Gamma\), so the evaluation formula and the zero
extension give the required invariance.

For covering Eisenstein constant terms, \(\Gamma\) is the ambient
rational subgroup and \(N\) is the adelic image of the unipotent radical.
The lift compatibility allows the measurable function on \(H\) to be
used in the unfolding integral on the projection group.
