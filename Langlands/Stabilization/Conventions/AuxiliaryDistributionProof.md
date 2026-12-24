# Proof of change of auxiliary data on stable linear forms

`auxiliaryDistribution` proves `AuxiliaryDistributionStatement`. Write $w(p,q)$ for the unit `L.weight p q`, $S_p$ for the stable orbital form `(S.tests h).eval p` on the source quotient and $S_q$ for `(T.tests k).eval q` on the target quotient.

The formula on tests comes from `Transition.tests_apply`. Its hypothesis is phrased with the base map `L.base`, and the field `Aligned.base_eq` of the alignment identifies `L.base` with the chart map `I.map`. So the hypothesis $I(\mathrm{pr}\,p)=\mathrm{pr}\,q$ of the statement gives $(L f)(q)=w(p,q)f(p)$.

For the stable quotients, apply `Transition.Aligned.descent` to the alignment, the target coherence and the two local constancy hypotheses, with the Library theorems `stableCovariance`, `transitionClass` and `transitionDensity` as its inputs. It gives a unique linear isomorphism $b$ of stable quotients that sends the class of $f$ to the class of `L.tests f` and satisfies $S_q(bx)=w(p,q)S_p(x)$ for paired regular points. These are the first two conditions of the statement, and the uniqueness of $b$ is the uniqueness from descent, since a map satisfying the statement's conditions satisfies those of descent.

The map on algebraic duals is `b.symm.dualMap`, so $(d\delta)(bx)=\delta(b^{-1}bx)=\delta(x)$. For the formula on stable orbital forms, write a target class as $y=bx$, which is possible since $b$ is surjective. Then
$$(dS_p)(bx)=S_p(x)=w(p,q)^{-1}\,w(p,q)\,S_p(x)=w(p,q)^{-1}S_q(bx),$$
where the middle step cancels the unit $w(p,q)$ (`inv_mul_cancel_left₀`). Uniqueness of $d$ holds for the same reason: a linear isomorphism $e$ with $(e\delta)(bx)=\delta(x)$ agrees with `b.symm.dualMap` at every $bx$, hence at every target class, so $e$ equals it.
