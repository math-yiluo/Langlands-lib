# Closed unitary orbits of similitudes with separable spectrum

Throughout, \(A\) is a complete finite-dimensional normed real algebra
with a real-linear anti-involution \(\sigma\), and \(c\) is a fixed real
unit. The similitude level is the set of units \(x\) of \(A\) with
\(x\,\sigma(x)=c\). The unitary group \(\{k : k\,\sigma(k)=1\}\) acts on
this level by conjugation.

Suppose a point of the similitude level is in the closure of a unitary
orbit. If the orbit under all algebra units is closed in \(A\), the
limit point is in that ambient orbit. Because \(A\) is a
finite-dimensional real space with its module topology, the ambient
orbit map is open onto the orbit. A nearby member of the unitary orbit
is therefore conjugate to the limit by a unit close to the identity.
The unitary correction of `NearbyUnitaryConjugation`, which uses the
real normed structure of \(A\) and the fixed multiplier \(c\), turns
this small change of basis into a unitary conjugator. The limit
therefore belongs to the unitary orbit. This is
`isClosed_unitaryOrbit_of_isClosed_ambientOrbit`.

`isClosed_unitaryOrbit_of_separable` supplies the closedness of the
ambient orbit from the separable-polynomial criterion for closed
algebra-unit orbits. Besides the real setup above, it takes an
auxiliary field \(K\) that is a T1 topological division ring, an
algebra structure of \(A\) over \(K\) with \(A\) finite-dimensional over
\(K\), and the hypothesis that the topology of \(A\) is the \(K\)-module
topology. The point must be annihilated by a separable polynomial over
\(K\). The real hypotheses on \(A\) are needed: over the rationals the
analogous statement fails for \(2\times 2\) matrices with transpose,
since the rational orthogonal orbit of \(\operatorname{diag}(1,-1)\)
accumulates at a reflection that it does not contain.

`isClosed_unitaryOrbit_of_separable_complex` is the case \(K=\mathbb C\)
for an algebra that is in addition a finite-dimensional normed complex
algebra, whose normed topology is its complex module topology.
