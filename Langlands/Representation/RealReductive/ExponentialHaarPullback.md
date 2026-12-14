# Haar integration on an exponential domain

`Langlands.RealReductive.exponentialHaarPullback` proves
`ExponentialHaarPullbackStatement R`. Assume that the zero group is the whole
group and that the exponential has a smooth ambient left inverse on an open
neighborhood $V$ of zero in the Lie algebra. Then $\exp V$ is open. Given a
Haar measure $\mu$ on the zero group, the proof constructs an additive Haar
measure $\sigma$ and a real density $j$ smooth on $V$ with $j(0)=1$. For
continuous compactly supported complex functions with support in $\exp V$,
$$
\int f(g)\,d\mu(g)=\int_V j(X) f(\exp X)\,d\sigma(X).
$$

## Proof

First work in a subgroup of the units with `IsExpLieAlgebra`. Choose a basis
$b$ with coordinate isomorphism $B:\mathbb R^d\to\mathfrak g$, put
$U=B^{-1}(V)$ and write $\Phi(x)=\exp(Bx)$. Let $F$ be the ambient algebra
value of $\Phi$. By `IsExpLieAlgebra.coe_leftJacobian`, the linear map
$D_x=$ `leftJacobian b Φ x` satisfies
$$
 B(D_x w)=\Phi(x)^{-1}DF(x)w
$$
in the ambient algebra. For the given left inverse $L$, the identity
$L\circ F=B$ on $U$ implies injectivity of $\Phi$ there. Differentiating at
any $x\in U$ gives $DL(F(x))DF(x)=B$ with $B$ viewed in the ambient
algebra. Thus $DF(x)$ is injective, so $D_x$ is an injective endomorphism
of $\mathbb R^d$ and has nonzero determinant. The inverse function theorem
`IsExpLieAlgebra.exists_openPartialHomeomorph_of_det_ne_zero` now shows that
$\Phi$ carries each open subset of $U$ to an open set.

The derivative of the ambient exponential at zero is the identity, so
$\det D_0=1$. The inverse group element has ambient value $\exp(-Bx)$.
Smoothness of this function, of $DF$ and of the determinant
(`Langlands.Analysis.contDiff_continuousLinearMap_det`) gives smoothness
of $x\mapsto\det D_x$. Hence $J(x)=|\det D_x|$ is continuous everywhere
and smooth on $U$.

`IsExpLieAlgebra.exists_isChartDensity_leftJacobian` gives a constant
$\kappa>0$ and an open cover of $U$ on which the local density is
$\kappa J$. To pass to all of $U$, let $\nu$ be the pushforward by $\Phi$
of $\kappa J(x)\,dx$ restricted to $U$. For any open $W\subseteq U$,
injectivity gives $\Phi^{-1}(\Phi W)\cap U=W$. Thus restricting $\nu$ to
$\Phi W$ amounts to restricting the source measure to $W$. On each cover
member, `IsChartDensity.restrict_image_eq_map` identifies this restriction
with Haar measure restricted to $\Phi W$. Apply `Measure.restrict_biUnion_congr`
to the images of a countable subcover to obtain equality on $\Phi U$.
This step needs no bound on $U$ or finiteness of its measure.

Take $\sigma=B_*(\kappa\,dx)$ and $j=J\circ B^{-1}$. The formula for
integration against a measure with density yields the asserted change of
variables with the left integral restricted to the exponential image.
Finally, `R.rangeEquiv` identifies the full zero group with the linear
realization. Transport Haar measure and the test function along this
isomorphism. The support hypothesis lets us remove the restriction on the
left integral.
