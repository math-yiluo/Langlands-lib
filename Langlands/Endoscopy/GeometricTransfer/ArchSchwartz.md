# From smooth compactly supported tests to Schwartz functions

Mœglin–Waldspurger, vol. 1, I.5.2, pp. 120–121 give the archimedean
smooth test space its locally convex inductive limit topology over compact
support bounds. This module gives a continuity criterion for passing from
this topology to the Harish-Chandra Schwartz topology used by the invariant
integral estimates in `ChamberCayleyJet`.

Let $X$ be a barrelled complex topological vector space with its additive
uniformity. For a family of smooth functions $F_x$ on $^0G$,
`EvaluationForms` means that each $x\mapsto F_x(g)$ is continuous linear.
The first left invariant derivative at $g$ in direction $Y$ is a pointwise
limit of the continuous linear difference quotients along $g\exp(tY)$.
The filter at zero with zero removed is countably generated. The
Banach–Steinhaus theorem in `continuousLinearMapOfTendsto` makes the limit
continuous linear. The right invariant derivative at $g$ uses the left
invariant direction $\operatorname{Ad}(g^{-1})Y$. Induction on the two
words proves `EvaluationForms.mixed`.

For a linear map into the Schwartz space, each defining seminorm pulled
back to $X$ is lower semicontinuous. In extended nonnegative reals it is a
supremum of continuous functions, the norms of the derivative evaluations
multiplied by the fixed finite weights. Schwartz membership makes the
supremum finite and allows the passage to real values. Barrelledness now
gives continuity of the seminorm, proving `continuous_schwartz_of_eval`.

`Space.continuous_schwartz` applies this on each complete fixed support
stage. Countability of the uniformity gives the Baire property there.
The continuity criterion for the inductive limit finishes the proof.

For an inner type group, `zeroInclusion` takes the ordinary smooth compactly
supported functions on $^0G$ in its exponential manifold structure to the
same functions in the Schwartz space. The estimates in `SliceSchwartzTest`
apply because each mixed derivative remains continuous and compactly
supported. Completeness from `ArchStageComplete` and continuity of scalar
evaluations give `continuous_zeroInclusion`.
