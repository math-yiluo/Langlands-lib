# Approaching the wall from inside a regular chamber

This constructs the domain for continuation from an interior germ to a wall in the argument of Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 434–436 and 462. The domain is obtained from the fixed real roots and local avoidance of unwanted phases.

`IsGenericCartanShift` records a compact displacement taking $k$ to $l$ such that exactly the fixed real roots of $k$ have character one at $l$. Assuming the zero group is the whole group, the Cartan is theta stable and $k$ is compact, one can take the displacement in any prescribed neighborhood of zero. Indeed, take the compact component of a small multiple of the phase-avoiding direction. Its split component contributes nothing to the imaginary parts of the roots.

`fixedOpenChamber` is given by strict positivity on all fixed real roots positive at the initial split direction $d$, so it is convex. If $k\exp d$ is regular, then $l\exp Y$ is regular for every $Y$ in this chamber. The modulus and phase test would otherwise give a fixed real root vanishing at $Y$, and one of its two signs is positive at $d$.

For a defining facet at $Z$ with root $α$, the split vectors $Z+sH_α$ lie in this open chamber for all sufficiently small $s>0$. Every fixed positive root is nonnegative at $Z$. Those vanishing there agree with $α$ by reducedness and positivity at $d$, so the slope is two. All others stay positive by continuity, uniformly for the finite set of roots.
