# Integration from a maximal torus period condition

For a real linear map $d$ between ambient Banach algebras and a subgroup $K$ of source units, `IsExponentialLift K d F` requires $F(\exp X)=\exp(dX)$ throughout the subgroup Lie algebra. The definition isolates the conclusion of `PreservesLieBracketOn.exists_exp_lift` in `CompactLift` so one can study the lift before knowing any regularity.

`PreservesLieBracketOn.exists_continuous_hom` integrates a bracket-preserving map on the Lie algebra of a compact connected linear group with invariant positive form. The source algebra is finite dimensional. The only period condition is that $\exp(dX)=1$ when $\exp X=1$ on a maximal commutative subspace of the subgroup Lie algebra.

Start with the exponential lift from `CompactLift`. Covariance there gives the rule for conjugation by exponentials. Its simultaneous logarithm lemma gives the product rule for $g\exp Y$ whenever $g$ commutes with $Y$. Fix $g$ and set $D=\operatorname{Ad}(g^{-1})-1$. Invariance and positivity give a splitting into the range and kernel of $D$ by `fixedSpaceBilinearSplitting`. Use the slice $\exp X\,(g\exp Y)\exp(-X)$ from `SemisimpleConjugationCoordinates` for $X$ in the range and $Y$ in the kernel. The two rules express the value of the lift on the slice, translated on the left by $F(g)^{-1}$, as

$$\exp(d(\operatorname{Ad}(g^{-1})X))\exp(dY)\exp(-dX).$$

Its derivative at zero is $d(DX+Y)$. Since $DX+Y$ is the invertible differential of the slice in the exponential chart centered at $g$, the inverse function theorem gives derivative $d$ for $V\mapsto F(g)^{-1}F(g\exp V)$ at zero. Thus $F(g\exp(tX))\exp(-t dX)$ has zero derivative everywhere. Comparing $t=0,1$ and using surjectivity of the exponential proves multiplicativity on $K$. The product formula in exponential charts also gives continuity into the target units.
