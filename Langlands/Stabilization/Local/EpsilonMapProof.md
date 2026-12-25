# Recovering the map from the regular defect

`Epsilon.epsilonMap` proves `EpsilonMapStatement` for the nonarchimedean
construction of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.4.4, pp. 974–978. The local defect, patching,
detection and two evaluation statements remain hypotheses, as in the
statement; the proof only combines them.

Two private lemmas of the module concern the inclusion `ofCompact` of
compact orbital classes among the almost compact ones. `eval_ofCompact`
says that a compact class and its image have the same orbital values: on
a compact test, the cutoff at the height of an orbital form leaves that
form unchanged by `OrbitalChart.atHeight`. `ofCompact_injective` follows
from it and the separation of the compact orbital quotient,
`Endoscopy.SimultaneousTransfer.orbitalQuotient`.

`GeometricData.injective_values` applies the detection statement to the
chosen regular locus $V$: an almost compact class is determined by its
orbital values on $V$. To show that the prescribed values are in the
image, `GeometricData.patched` uses the local defect statement at each
parameter, with its finite-dimensional local test quotient and weighted
germ data, to represent the defect near each parameter by a compact
class. These local representatives and the exterior comparison `Away`
are the inputs of the patching statement, which gives the values of the
defect on $V$ as the orbital values of $\theta(f)$ plus a compact
correction. Applying the left inverse in the definition of `epsilon`
therefore recovers a class with exactly those values, and injectivity
gives uniqueness.

`GeometricData.lift_identity` compares two linear functionals on Levi
distributions: the defect at $f$ and evaluation at the recovered class
under an extension $R$ of the height pairing. By the compatibility of $R$
with regular evaluations in the evaluation statement they agree on the
regular evaluations at $V$, hence on their span. The evaluation germ
statement gives the ordinary Shalika property of the second functional
near each parameter, so the last implication of the local defect
statement extends the agreement to the distributions supported at that
parameter. Induction over the supremum of these subspaces gives agreement
on all geometric distributions.

By uniqueness, the difference between the recovered class and
$\theta(f)$ is the image of a compact class, and applying the linear left
inverse of the injective map `ofCompact` gives a linear choice $c$ of
compact correction. Finally `representatives` chooses a linear section of
the almost compact quotient map. Its values are almost compact functions,
which are bi-invariant under a compact open subgroup by the definition of
`HeightChart.ac`.
