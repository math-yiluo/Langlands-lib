# Determining the action on the split part

`splitActions_finite` proves `SplitActionsStatement`. The argument uses
restricted weight spaces and the decomposition of the real reductive
Lie algebra into its centre and derived algebra.

Suppose the Lie automorphism $\varphi$ restricts to $A$ on the split
part. A nonzero vector of weight $\alpha$ pulls back under $\varphi^{-1}$
to a nonzero vector of weight $\alpha\circ A$. This gives a self-map of
the finite set of weights, including the zero weight when present. It
is injective because $A$ is injective and hence surjective in finite
dimension.

If two restrictions give the same map on weights, then the difference
of their values at each $Y$ is killed by every positive root.
`SplitGrowth.commute_of_rootKernel` gives centrality. Write $Y=Z+D$
in the ambient Lie algebra, with $Z$ central and $D$ in the derived
algebra. The two automorphisms agree on $Z$ and preserve the derived
algebra. Thus the same difference lies in the derived algebra and must
vanish by `isCompl_center_derived_of_radical_eq_center`. The injection
into the set of weight maps proves finiteness.

Two powers of the weight map agree by finiteness. Cancelling the smaller
power gives a positive period $m$. If the prescribed central action
$\theta$ has positive period $n$ on the centre, use the exponent $mn$.
All weights agree on $A^{mn}Y$ and $Y$. By induction the difference
$A^kY-\theta^k Z$ lies in the derived algebra for every $k$, since
$\theta^k Z$ stays central. At $k=mn$ the central term is $Z$. Subtracting
$Y-Z$ shows that $A^{mn}Y-Y$ is derived. The same centrality and
intersection argument now proves $A^{mn}Y=Y$.
