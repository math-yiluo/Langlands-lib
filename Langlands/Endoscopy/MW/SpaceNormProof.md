# Comparing the geometric class images

`spaceNorm` proves `SpaceNormStatement`. First fix two origins $e,f$ in
the pinned fibre. `CentralFibre.ratio` supplies the central point $z=ef^{-1}$.
The central action in `IsInduced` and the defining quotient identification
give $[g,\bar e]=[g\xi(z),\bar f]$ in `balance`. Lift $z$ to the pinned
source torus by `RootCentre.lift_unique`. Multiplying the original torus
parameter on the right by that lift preserves the source point, and the
restriction formula with `balance` gives exactly the same target point.
This proves `independent`.

The source chart origin belongs to the pinned fibre by `fibre_iff`. At its
class the target bijection is right multiplication by $(e'_N)^{-1}$ followed
by `CentralProduct.chart`. It intertwines the left actions directly. For the
right actions, `target_central` evaluates the identity adjoint at $e'_N$
to give $e'_N\beta(g)=ge'_N$. The two action formulas imply the conjugation
formula. The specified values on all $g e'_N$ determine the bijection uniquely.

In `compares`, change any origin to the chart origin by `independent`
and use the bijection and its conjugation formula to read the witnesses
as those of `classImage`. In reverse, take the chart origin itself.
Finally `classes` applies `TwistedTransferFactor.geometricNorm` to the
resulting image in coordinates. This yields the target domain, invariance,
source semisimplicity, the orbit formula and the relative strong regularity
test. For surjectivity onto semisimple source points, `torusReduction`
puts such a point in the source chart and the same parameter gives a target
point with conjugator one.
