# A homology complement for the Tate pairing

`TraceHomologyComplementStatement` is the calculation at a single point
underlying the use of a quasi-lift in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §7.1.4 (pp. 111–112), §7.5.3 (pp. 123–124), and
§7.7.4–5 (pp. 129–130). It concerns the initial point before specialization.

Let ℓ be prime and K algebraically closed of prime characteristic different
from ℓ. Work with separated schemes of finite type over K. Let f from P
to S be smooth of relative dimension d, and P₀ its fibre over a K-point r.
Write H for the relative homology complex of f. Take a smooth proper
geometrically connected commutative group G of dimension e. Assume every
ample line bundle on G has nonzero e-th cup power of its first Chern class
for some trivialization of the twist. Let a from G to P₀ and q from P₀ to
G compose to multiplication by a positive integer N.

Factor r on underlying schemes as w followed by g through a scheme Y.
Take points x of S and y of Y, an isomorphism θ from evaluation at x to
pullback along g followed by evaluation at y, and an isomorphism E from
the degree −1 stalk functor at y to pullback along w followed by degree
−1 on the point. These are supplied comparisons. No choice of a strict
localization is needed for this calculation.

* `traceHomologyProjection` applies the stalk comparison induced by θ,
  then E, then undoes the factorization by `pullVia` and applies the
  specified map out of the pulled complex.
* `HasTraceRadical` concerns a pairing ω on ordinary cohomology in degree
  −1 of H. For some trace-compatible base change, some homology push along
  q and a form realizing ω at x, the kernel of the form equals the kernel
  of the resulting `traceHomologyProjection`. This records the radical
  condition for a specified quotient. The definition requires neither
  surjectivity nor a lift.

Assume `HasTraceRadical` and take any j satisfying `IsTraceHomologyLift`
for a. Write L for the `geometricCapMap` into the stalk obtained from j.
There exists a radical projection p from the stalk to first homology of G
such that p composed with L is bijective and sends each z to Nz. Thus L
parametrizes a complement even before dividing by N. In the application
q is the Chevalley projection on the neutral group. The statement takes
the radical condition as a hypothesis and makes no assertion about
specialization to other points.
