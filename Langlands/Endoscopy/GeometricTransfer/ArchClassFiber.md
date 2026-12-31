# Transfer over a semisimple class parameter

`ArchIntegrals.Parameters.ClassFiber` specializes the support conditions of
`ArchJordan` to one value $x$ of the source parameter and the full norm fiber
on realized semisimple parameters. The model is geometric transfer on a
prescribed support in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.5.2 and I.5.7.

For source and target parameters $p,q$ and a parameter map $n$, the data
require rational Jordan decompositions and invariance under deletion of
the unipotent part as in `JordanParameter`. The prescribed sets consist
exactly of the semisimple points satisfying $p(s)=x$ and $n(q(t))=x$,
respectively. The value $x$ need not be attained on rational source points.
On target semisimple points we assume that equality of $q$ is equivalent to
a given relation `rel`, and that the fiber of $n$ at $x$ intersected with
the realized semisimple parameters is finite. The default relation is
geometric conjugacy. For stable classes one must supply the stable relation
and its classification by the parameter. This distinction matters at
singular semisimple points (I.4.4, (st1), and I.4.7). The matching equations
have their own strongly regular domain.

`image` identifies that intersection with the image of the prescribed target
set $U$. `finite_classes` selects finitely many elements in $U$ with the same
parameter image, and applies the classification hypothesis to prove that
their `rel`-classes among semisimple points cover precisely $U$. All
these assertions allow an empty fiber. `maps`, `source_mem` and `target_mem`
supply the finite-set conditions for `Parameters.measuredOver`, using the
singleton $\{x\}$ even in a component with empty rational intersection.
`ClassFiber.transferGeom` applies that map for continuous test transfer
satisfying the matching equations with dense rows and continuous stable
orbital functions in the regular variable. `pairing` gives its transpose
identity including the dual measure lines.
