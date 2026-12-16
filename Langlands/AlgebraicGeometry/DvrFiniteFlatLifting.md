# Uniform lifting into a finite flat scheme with étale generic fibre

For a commutative ring $R$, `FactorsModPow I n r` says that the scheme map
$r:Z\to\operatorname{Spec}R$ factors through $\operatorname{Spec}(R/I^{n+1})$.
The index follows `AdicAffinePoints.quotientMap`. In particular, zero
corresponds to the first power of the ideal.

`Langlands.AlgebraicGeometry.DvrFiniteFlatLiftingStatement` fixes a complete
discrete valuation ring $R$ with maximal ideal $I$ and fraction field $K$.
Fix a finite flat scheme $X$ over $R$ whose base change to $K$ is étale. Write
$Y_j=\operatorname{Spec}(R/I^{j+1})\times_{\operatorname{Spec}R}Y$.
For each $m$ there should exist $m\le n<N$ such that for **every** finite
flat $Y$ over $R$ and every $R$-morphism $F:Y_N\to X$ there is a unique
$R$-morphism $g:Y\to X$ agreeing with $F$ on $Y_n$.

Agreement means equality after composition with every $Z\to Y_N$ whose
structure map factors through $\operatorname{Spec}(R/I^{n+1})$. These
are precisely the tests through $Y_n$, by the pullback property and the
monomorphism of the closed immersion at level $N$. Uniqueness refers to
agreement at the intermediate index $n$. The assertion does not demand
uniqueness among all lifts agreeing at the smaller index $m$.

## Origin

This auxiliary statement is for Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.5, printed pp. 43–44, the cartesian diagram and Lemma 3.5.2
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
It is the affine interpretation of an algebraic lifting estimate. Write
$A$ and $C$ for the coordinate algebras of $X$ and $Y$. Clearing denominators
in a separability tensor for $K\otimes_R A$ gives a loss $d$ determined by
$X$. With $n=m+d$, the precision $n+1$ exceeds $d$. A lift from precision
$n+1+d$ to $C$ agreeing uniquely at precision $n+1$ would give the assertion
by first restricting $F$ from index $N=n+d+1$. The algebra $C$ is finite
free over $R$, hence complete with injective uniformizer action. Allowing all
such $Y$ accommodates both a perturbed cover and its product with a finite
flat acting scheme. This module defines the factorization test and states
the lifting assertion.
