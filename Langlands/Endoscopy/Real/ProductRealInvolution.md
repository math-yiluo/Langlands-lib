# Involutions and ordinary discrete series characters

Let $R$ be a real reductive group on $G$, with Haar measure $\mu$ on its norm-one subgroup. Suppose this subgroup is all of $G$. Then `sliceAction` expresses a continuous automorphism $\sigma$ of $G$ in the coordinates of the subgroup. For an involution it preserves $\mu$, by `RankinSelberg.measurePreserving_involutive_automorphism`. `SmoothMap` uses the exponential atlas of $R$.

## Pullback

For `DiscreteTerm R μ π Θ`, `DiscreteTerm.discrete_pullback` proves that $\pi\circ\sigma$ is discrete when $\sigma$ is involutive. Transport $\mu$ to $G$ and use `discreteSeriesHilbertCoefficients` for both actions. Surjectivity preserves irreducibility. Unitarity pulls back directly, and every matrix coefficient of the new action is obtained by composing an old coefficient with a Haar preserving map. The test with all Hilbert vectors avoids any hypothesis that $\sigma$ fixes the maximal compact subgroup.

`DiscreteTerm.pullback` also assumes a trivial split Lie component, smoothness of $\sigma$, and preservation of the regular set. It proves the discrete term assertion with character $\Theta\circ\mathrm{sliceAction}(\sigma)$. By `mem_testFunction_of_fullSlice` the test space for the trivial split character consists of smooth functions of compact support. Given a test $f$, use the trace identity at $f\circ\sigma$. The change of variables by the slice involution gives both the scalar character integral at $f$ and the integral of the new action against $f$ on each vector. Thus the same trace class operator witnesses the new identity. Regular continuity follows by composition.

## From Cartan invariance to a unitary intertwiner

`DiscreteTerm.intertwiner` assumes `IsConnectedRealPoints`, a compact Cartan with preconnected subgroup, and the same smooth regularity preserving involution. Suppose the character and its pullback agree on the regular points of this Cartan. The compact Cartan gives the two full slice hypotheses. Apply `DiscreteTerm.common_summand` with scalar one to the discrete term and its pullback. By `ComponentSummand.model` both have isometric identifications with the same finite index induced representation. Composing the first identification with the inverse of the second gives a unitary $U$ satisfying $U\pi(g)=\pi(\sigma g)U$.

This is a refinement of the component model argument for `DiscreteTerm.equivalent_of_proportional` that retains the isometry needed to extend a representation. It makes no normalization choice for $U$ and does not assert $U^2=1$.
