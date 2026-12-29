# Separability on the generic fibre of a branch

Write $R=k[[t]]$, $K=k((t))$ and let $A$ be the integral closure of $R$ in a
finite extension $F$ of $K$. In `Branch.generic_square`, localizing $A$ at
the nonzero elements of $R$ gives $F$ by `IsIntegralClosure.isLocalization`.
The corresponding pushout of rings gives the pullback square identifying
$\operatorname{Spec} F$ with the generic fibre of $\operatorname{Spec} A$
over the disc.

Suppose the Laurent point of the disc maps into an open where the cover is
étale. [`PointedSmoothLocus.etale_of_range`](PointedSmoothLocusProof.md)
makes the pullback of the cover to that point étale. The open immersion of
the branch into the cover over the disc pulls back to an open immersion of
$\operatorname{Spec} F$ into this étale fibre. Its composite with the fibre
projection is étale. `Branch.separable` passes to the corresponding étale
$K$-algebra and deduces separability from formal unramifiedness.
