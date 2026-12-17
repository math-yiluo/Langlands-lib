# Supports of intermediate extensions and simple objects

For a bounded constructible complex $K$ on $X$, `nonzeroLocus` consists
of the points where some ordinary cohomology module has nonzero geometric
stalk. `closedSupport` is its Zariski closure. This convention takes account
of the fact that the nonzero locus of a constructible complex can fail
to be closed.

`SimpleSupportStatement` applies over finite fields and their algebraic
closures to finite-type schemes, with $\ell$ different from the characteristic.
For a middle perverse sheaf $K$ write $S$ for its nonzero locus. If $K$
satisfies `NoBoundary` for an open immersion $j:U\hookrightarrow X$, then
$$
\overline S=\overline{S\cap j(U)}.
$$
This applies in particular to objects in the image of the intermediate
extension in `OpenIntermediate`. For a simple perverse sheaf the closed
support is irreducible, including the assertion of nonemptiness.

These are support consequences of the characterization of intermediate
extension and the description of simple objects in Beilinson, Bernstein
and Deligne, *Faisceaux pervers* (1982), 1.4.21–26 and 4.3.1–4,
pp. 53–55 and 112–113. The formulation isolates the support assertions
from the classification by lisse sheaves on smooth strata.
