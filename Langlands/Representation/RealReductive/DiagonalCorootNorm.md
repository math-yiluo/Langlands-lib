# The norm comparison for diagonal restriction

With the product coordinates of `DiagonalParameter`, write $\Lambda_1$ and
$\Lambda_2$ for the restrictions of an ambient parameter to the factors.
`leftWeight` gives the first restriction and `swap` exchanges the coordinate
maps. The diagonal restriction from `DiagonalRestriction` is the sum of the
factor restrictions. The internal quadratic form `factorNormSq` is

$$
F(\Lambda)=N(\Lambda_1)+N(\Lambda_2),
$$

where $N$ is the squared norm of real coroot evaluations in the smaller
algebra. This form permits a comparison using just its compact root system.

For a normalized ambient bracket, suppose the first component of the positive
root vector is nonzero. Projecting the eigenvalue equation to that component
shows the root factors through the first Cartan. The first component of the
coroot then acts with eigenvalue two on the full root vector, forcing its
second component to vanish. Projecting the bracket shows that the coroot is
in the first factor as well, and gives a normalized root there. The reflection
thus acts by a root reflection in the first factor and fixes the second
restriction. Exchanging the two factors handles the other case. The
invariance in `CorootNorm` and generation by reflections prove that $F$ is
invariant under the ambient reflection group.

The pairing inequality gives $N(\Lambda_1+\Lambda_2)\le 2F(\Lambda)$, with
equality when both factors have equal real evaluations on all the compact
coroots. Under that hypothesis, the norm of the diagonal restriction of any
Weyl translate is at most that of the original restriction. For a lowest
shifted compact weight $\mu$, `DiagonalCartan.parameter` provides a translate
whose restriction pairs with $\mu$ to give $N(\mu)$. The pairing inequality
again bounds $N(\mu)$ by the norm of that restriction. Combining these
bounds proves `lowest_le` under the unitary form, Cartan, local finiteness
and central action hypotheses of the parameter identity.
