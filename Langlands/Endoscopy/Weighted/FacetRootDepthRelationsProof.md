# Inequalities for root depths under adjoint translation

`facetRootDepthRelations` proves `FacetRootDepthRelationsStatement`. Put
\(H_d(Y)=\texttt{C.splitBound}\ v\ d\ (\operatorname{Ad}(z)Y)\).
The hypothesis identifies this filtration with `rootBound C q`.

First the proof shows that \(H\) is `SubsystemMotion.Compatible`. Linearity
of the adjoint action transfers closure under addition and scaling by integral
scalars from the original chart bounds. Preservation of the Lie bracket
transfers the inclusion \([H_d,H_e]\subseteq H_{d+e}\) by `splitBound_lie`.
On a toral vector, the description by `rootBound` gives exactly the toral
valuation condition since all root coordinates are zero.

For the chosen root vector \(X_a\), `Denominator.expand_symm_root` gives a
single nonzero coordinate, equal to one at \(a\). Hence \(H_d(X_a)\) is
equivalent to \(d-q(a)\leq 0\). Applying `Compatible.depth_opposite` and
`Compatible.depth_sum` with these thresholds gives \(q(a)+q(b)\leq 0\)
when the roots are opposite and \(q(a)+q(b)\leq q(c)\) when their sum is
the root indexed by \(c\). These lemmas use the good-prime and rank bounds
and normalization of the chart to control the bracket constants.
