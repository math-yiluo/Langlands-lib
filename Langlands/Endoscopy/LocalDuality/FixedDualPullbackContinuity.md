# Continuity of pullback on fixed dual points

Let $f:M\to N$ intertwine integral representations $\rho$ and $\tau$ of
the same group. The map [`fixedDualPullback`](TorusRestriction.md) sends
a fixed character $\kappa$ of $N$ to $\kappa\circ f$ on $M$.

`Langlands.Endoscopy.LocalDuality.continuous_fixedDualPullback` proves
that this map is continuous. The [topology on fixed characters](Components.md)
is induced by the evaluation coordinates. For each $x\in M$, evaluating
the pullback at $x$ amounts to evaluating $\kappa$ at $f(x)$. Each such
coordinate is continuous, so the pullback is continuous.
