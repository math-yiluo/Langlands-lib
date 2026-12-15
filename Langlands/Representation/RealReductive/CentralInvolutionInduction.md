# Induction after extension by a central involution

Let $H$ be open in a topological group $G$, let $c$ be central with $c^2=1$,
and assume $U=H\langle c\rangle$ is normal of finite index. Given a Hilbert
representation $\sigma$ of $H$ and a complex scalar $a$ with $a^2=1$, require
$\sigma(c)=aI$ whenever $c\in H$.

`centralInvolutionInduction` induces `centralInvolutionExtension` from $U$
to $G$. Openness of $H$ makes $U$ open, so `finiteIndexHilbertInduction`
gives a continuous action. Reindexing the sum by a finite ordinal via
`LinearIsometryEquiv.piLpCongrLeft` keeps the carrier in the universe of
$\sigma$. The inverse reindexing `centralInvolutionInductionEquiv` intertwines
the resulting action with the original quotient model. Unitarity passes
through extension, induction and transport.

Suppose also that $H$ is normal and $\sigma$ is irreducible and unitary.
If, for every $g\notin U$, all bounded intertwiners from $\sigma$ to
$h\mapsto\sigma(ghg^{-1})$ vanish, `centralInvolutionInduction_irreducible`
gives irreducibility. Indeed the extended representation stays irreducible
on restriction to $H$, and restriction also kills all the intertwiners
required by `isTopologicallyIrreducible_finiteIndexInducedAction`. Transport
preserves that conclusion.
