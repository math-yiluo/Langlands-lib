# Restricted roots in a full split chart

This is a geometric consequence of the split root model for AGIKMS v3, §2.6, pp. 52–53. It identifies the root spaces used to test genericity in the Jacquet integral of §1.7, pp. 24–25.

For the generator $H$ in `SplitRadical`, put $t=(\log 2)/2$. Conjugation by $\exp(tH)$ doubles the upper coordinate. Hence it sends each element of the nilradical subgroup to its square. On the exponential of a vector $Y$ in a positive root space of weight $\beta$, the same conjugation yields the exponential of $\exp(t\beta(H))Y$. The square is the exponential of $2Y$ by the one-parameter law. Injectivity of the nilradical exponential and a nonzero choice of $Y$ give $\beta(H)=2$ in `eval`.

This value excludes a decomposition as the sum of two positive roots, so every positive root is simple. The chart selects a positive `root` for which $H$ is a positive multiple of a trace dual. If $P$ is minimal, a different simple root has nonpositive value on that trace dual by `simpleRestrictedRoot_apply_traceDual_nonpos`. This contradicts `eval`, proving `unique`. The nilradical and its opposite are therefore the root spaces of this root and its negative, respectively, by their definitions as sums of root spaces.
