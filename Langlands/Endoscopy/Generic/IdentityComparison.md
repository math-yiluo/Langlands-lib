# The identity relative factor and stable comparison

In the Fourier transfer argument for AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, Appendix D.3, pp. 184–185,
one needs stability for the individual factors. The following reduction
connects ordinary kernel comparison to the hypothesis of
[`StableKernelStatement`](StableKernel.md).

Consider an ordinary context with the same group $H$ in all three places,
over a nonarchimedean local field of characteristic zero with a chosen
algebraic closure. Assume $s=1$ and that the twisting cocycle is trivial.
`IdentityComparisonStatement` asserts that every relative value for two
diagrams is $1$. If a relative value exists for every such pair,
`unitDiagramData` satisfies `OrdinaryGeometry`. Its rows are the context
rows, its image consists of pairs admitting a diagram, and its factor is
the indicator of this image.

Under the same existence hypothesis, let $Q$ be a kernel for a unitary
additive character. Assume `LieGlobal.OrdinaryKernels`, compatibility of
the three copies of $Q$ with the context, and `IdentityIncidence`. Then
ordinary comparison holds for $Q$ on both sides with `identityLieData`.
Here `IdentityIncidence` requires every regular point to be a row and,
whenever at least one of $y,x$ is regular, a diagram for $(y,x)$ to
exist exactly when $x$ is stably conjugate to $y$. This qualification
matters because the stable relation also contains singular pairs, whereas
diagrams include regular charts.
