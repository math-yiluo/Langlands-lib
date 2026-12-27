# The split Whittaker equations from a Levi intertwiner

This is a criterion for applying the split principal series calculation to the ordinary and twisted equations of AGIKMS v3, Theorem 1.8.1, p. 27, with the normalization of §1.7 and the reductions of §§2.1–2.3 and §2.6. It concerns the minimal split presentations of [ArchimedeanSplitApplication](ArchimedeanSplitApplication.md).

Write $S$ for the source pair, $j$ for the target label and $w$ for its representative. In the ordinary case the target pair is $S$ and put $\delta(m)=w^{-1}mw$. In the twisted case put $\delta(m)=w^{-1}\tau(m)w$ with $\tau$ as in [ArchimedeanInverseTwist](ArchimedeanInverseTwist.md). A `LeviReturn` for a representation $\pi$ of the full Levi consists of a continuous linear equivalence $A$ on its space preserving the inducing functional $\ell$ and satisfying
\[
 A\pi(n)v=\pi(m)Av\qquad (m,n\text{ in the Levi},\ n=\delta(m)).
\]
`CompactReturn` combines this condition with a system of compact coordinates whose images along positive directions agree under the indicated Levi map, up to inversion of the circle. [ArchimedeanCompactGrades](ArchimedeanCompactGrades.md) constructs systems from split presentations. Compatibility of the system with the return map is a hypothesis.

For `InverseTwist` the group map is continuous because the group embeds into the units and the algebra involution $s$ is linear. Reversing multiplication gives $\operatorname{Ad}(\tau g)(sX)=s(\operatorname{Ad}(g)X)$. The split map is $\theta X=-sX$, so the centralizer maps into the target centralizer. Pulling back continuous real characters proves the corresponding inclusion for the zero Levi and gives `zeroMap`. Applying the involution to the exponential series and taking inverses gives `splitPartExp`, namely $\tau(\exp X)=\exp(\theta X)$ on the split part.

For either return let $E$ be the corresponding map on split coordinates. It is the lift's split map in the ordinary case, and its composite with $\theta$ in the twisted case. The formula for conjugating split exponentials gives $\exp(EX)=\delta(\exp X)$. If $\pi$ has split exponent $t$, covariance of $A$ and its surjectivity show that $t\circ E$ also acts as the exponent of $\pi$. `LeviReturn.parameter` uses `Component.SplitAction.unique` to conclude $t\circ E=t$. Restriction of covariance to the zero Levi gives `LeviReturn.gradedTransport` by applying the compact character test to the nonzero functional.

`SplitPresentation.stable` combines these two calculations with the axis transport for a compact self-lift or an inverse twist. With `Component.InducingDatum` for the tempered inducing representation, `whittaker_of_return` and `exceptional_of_return` use its split action and imaginary exponent to apply the split gallery comparison. For the given entire Jacquet families the conclusions are
\[
 \Omega'_{w t}\circ N(t)=\Omega_t,\qquad
 \Omega'_{w t}\circ N(t)=L_{\varepsilon t}\circ L(\varepsilon),
\]
respectively. In the second equation $L$ denotes the Jacquet family on the translated source, and $L(\varepsilon)$ denotes the translation operator. This branch requires an equal-chamber label carrying the parabolic data. Both results assume cuspidal Jacquet existence, the split presentation with its analytic tests, equality of the chart scales with the normalizing constants on crossings, and the normalization of $N$ by the indicated integral and pinned product. The Levi equivalence does not occur as an extra operator in either equation.
