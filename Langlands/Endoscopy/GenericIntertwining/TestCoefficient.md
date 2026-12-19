# The local coefficient from one compact outer test

This is a form of the reduction in AGIKMS §§2.1–2.3 for the Jacquet
functionals of §1.8. Consider two refinements $S,T$ of $Q=LU$, two inner
linear forms $\Omega,\Omega'$, and two ambient Whittaker functionals
$\Lambda,\Lambda'$ for the same character. Suppose the space of Whittaker
functionals on the source has complex dimension one. Let $J$ intertwine
the inner representations.

`JacquetCell.IsOpenChart` means that for the common outer cell $o$ the map
$y\mapsto Qo.\mathrm{long}^{-1}y$ is an open embedding in $Q\backslash G$.
Assume this geometric property, local compactness of the outer domain and
the two `IsTestJacquet` identities with the same Haar measure. Each identity
can be obtained separately by `isTestJacquet_of_stages`. The theorem
`Refinement.localCoefficient_test` requires just one inner section $\varphi$
with
$$
  C\,\Omega'(J\varphi)=\Omega(\varphi)\ne 0.
$$
It proves that $C\,\Lambda'(\operatorname{induce}(J)f)=\Lambda(f)$ for every
direct section $f$.

Choose a compact open subgroup $W$ inside the intersection of the two test
neighborhoods and a direct section $g$ realizing $\varphi$ there, using
`exists_outerTest`. Its image under the induced operator realizes $J\varphi$
on the same subgroup. The two test identities now give the desired equality
at $g$, with common factor $\mu(W)$, finite and strictly positive by the
Haar property. Thus $\Lambda(g)$ is nonzero. The pullback of $\Lambda'$ by
the intertwiner, multiplied by $C$, belongs to the same Whittaker line as
$\Lambda$. Agreement at $g$ determines the scalar and proves the claim.

`Refinement.coefficient_of_test` specializes to a Weyl representative lying
in a compact subgroup of $L$, with the closed Levi and limit of compact
subgroups hypotheses of `WeylStepIntegral`. The ambient operator must
realize the Weyl integral at every evaluation point. The inner operator
must realize its integral at the identity for the measure transported
through the quotient equivalence. The theorem
`eq_induce_of_hasWeylIntegral` then identifies the ambient operator with the
induced one. This step requires convergence of these Weyl integrals. The
outer Jacquet integral need only be evaluated in the initial region for
each of the two test identities.
