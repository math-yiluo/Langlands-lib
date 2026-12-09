# DiscreteSeriesExistenceStatement

`Langlands.RealReductive.DiscreteSeriesExistenceStatement` states the
compact Cartan criterion for a linear real reductive group \(G\) of inner
type. Fix a Haar measure \(\mu\) on \(^{0}G=\ker H_G\). There exists an
irreducible Hilbert representation of \(G\) satisfying `IsDiscreteSeries R π μ`
whose split component \(A_G\) acts by a continuous scalar character
\(\chi:A_G\to\mathbb C^\times\) if and only if \(^{0}G\), with its real reductive structure
`R.zeroReductive hR`, satisfies `HasCompactCartan`. This means a Cartan
subalgebra of the Lie algebra of \(^{0}G\) lies in its compact Lie
algebra.

For every such representation the statement also gives the
Harish-Chandra module of \(\pi\) with an infinitesimal character for
\(\mathfrak g_\mathbb C\). The module uses the smooth \(K\)-finite
vectors in `π.toFrechet`. The compact and Lie algebra actions satisfy
`IsHarishChandraModuleOf`, and every element of the centre of the
complex universal enveloping algebra acts by a scalar.

This is S6.1 of the real reductive groups design note. Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed. (2000), II.5.1, p. 40, gives Harish-Chandra's
criterion for the semisimple case. The proof of II.5.4, p. 41,
uses the product of the connected semisimple part with the compact
central torus. The restriction to the identity component uses the
finite decomposition of II.5.5, p. 42. For the converse direction
the identity component has finite index in \(^{0}G\), so induction
from it gives discrete series of \(^{0}G\) among its irreducible
summands. The product \(G={}^{0}G\times A_G\) allows extension to \(G\)
by the trivial character of \(A_G\).

Every closed \(^{0}G\)-invariant subspace is invariant under the scalar
action of \(A_G\), so the restriction to \(^{0}G\) is irreducible. It is
unitary by `IsDiscreteSeries`. Wallach, *Real Reductive Groups I*
(1988), Theorems 3.4.10–11, pp. 85–86, gives admissibility and
irreducibility of its Harish-Chandra module. The \(A_G\)-action on the
infinitesimal module is scalar via the differential of \(\chi\).
Inner type ensures that the action of \(K\) fixes the enveloping
centre, so that scalar action follows from irreducibility of the
Harish-Chandra module. See Borel–Wallach 0.2.5 and 0.2.7, p. 4, and
0.3.1, p. 5, and Wallach, §§0.5.2–0.5.3, pp. 10–11.
