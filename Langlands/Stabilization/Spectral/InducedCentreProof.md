# Proof of the central identity for right translation

`inducedCentre` proves `InducedCentreStatement`.

Let $\rho$ be a representation of $G(\mathbb A_F)$ on `X.Space` with `X.IsRightAction ρ`, and put $\Gamma$ = `parabolicQuotientSubgroup F X.p X.iU X.l`. The proof applies the last component of `inducedRealization` (the proof of `InducedRealizationStatement`) to $\rho$, the trivial character $\xi = 1$, which is continuous and trivial on $\Gamma$, and this subgroup $\Gamma$. It returns a `Realization` of `characterTwist ρ 1` with the section-model graph `X.IsSectionModel 1`, together with almost everywhere strongly measurable orbits of the bounded operators. With $\rho$ and its right-action property these data form an element of `X.RealizedAction 1 Γ` whose underlying representation is exactly $\rho$.

For the trivial character every element $z$ of `RestrictionSplitCentre.canonicalSubgroup F G` lies in the kernel, so the central identity in the second component of `inducedSlice` (the proof of `InducedSliceStatement`) applies to every such $z$ and gives `characterTwist ρ 1 z y = y`. By `characterTwist_apply` the left side is $1\cdot\rho(z)y$, and removing the scalar $1$ gives $\rho(z)y = y$.
