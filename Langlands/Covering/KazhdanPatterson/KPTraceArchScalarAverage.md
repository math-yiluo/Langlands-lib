# Averaging scalar orbital transfers

`KPArchRadial.scalarAverageTransfer` proves `ScalarAverageTransferStatement`.
Let $F$ be a Hausdorff topological field in the sense that the ring operations
are continuous, with $F^\times$ and $G=\mathrm{GL}_r(F)$ locally compact and
second countable. Assume all positive powers on $F^\times$ are surjective.
Let $r,n>0$ and suppose $x^n$ is regular semisimple. Suppose the continuous
functions $f,g$ on $G$ satisfy `HasScalarOrbitalTransfer` at $x$ with weights
$d,d'$, that $f$ has compact support, and that $y^n$ stays in a fixed compact
set wherever $g(y)\ne 0$. Write

$$A h(y)=\int_{F^\times}h(aI\cdot y)\chi(a)\,dm(a)$$

for a continuous character $\chi$ and a Borel measure $m$ finite on compacts.
For each regular right invariant measure $\nu$ on $G_x\backslash G$, the result is
$d O_{x,\nu}(A f)=d' O_{x,\nu}(A g)$.

This is a consequence of scalar translation matching designed for the
complex power pullback of `KPFixedCentreScalarTransfer`. The proof adapts
the compact support argument of `KPTraceNonEllipticAverage` and
`KPStarOrbitalAverage`. Positive powers of units are proper by the open
mapping theorem and finiteness of their kernels. Taking determinants thus
bounds the scalars above any compact set. The closed embedding of the
regular orbit then bounds the conjugating cosets. For the second function
one uses the same argument at $x^n$, since $G_{x^n}=G_x$, together with
properness of $a\mapsto a^n$. Both integrands on the product are continuous
with compact support. Fubini reduces the identity to the hypothesis for
each scalar translate.
