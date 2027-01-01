# Exponential decay on finite blocks of a real discrete series

`DiscreteExponentialStatement` takes a real reductive group $G$ of inner type,
Iwasawa coordinates, a Haar measure on ${}^0G$, and an irreducible discrete
series representation $\pi$ with continuous scalar action of the split
component. Write $\Xi$ for the elementary spherical function of the chosen
coordinates and $\sigma$ for Cartan length. For linear maps $U,V$ from two
finite-dimensional complex normed spaces into the $K$-finite vectors of
$\pi$, there are $C,b>0$ such that for every $m\in{}^0G$ and every $x,y$

$$
 |\langle Ux,\pi(m)Vy\rangle|
 \le C\|x\|\|y\|\Xi(m)e^{-b\sigma(m)}.
$$

For every $\varepsilon<b$, the product of $\Xi e^{-b\sigma}$ and
$\Xi e^{\varepsilon\sigma}$ is integrable on ${}^0G$.

The spatial factors come from Arthur, *Harmonic Analysis of the Schwartz
Space of a Reductive Lie Group II*, (4.4) on p. 4.9 and Lemma 4.5 on
p. 4.10. They match the test coefficient and varying coefficient majorants
in `CoefficientRayStatement`. The constants here may depend on $\pi,U,V$.
Arthur's uniform polynomial dependence on the parameters is a separate
estimate.

The result follows by retaining half of the exponential margin in the
chamber estimate behind `squareIntegrableCoefficientDecay`. The strict
inequality on the leading exponents follows from the square-integrability
criterion of `coefficientAsymptotics`. Only finitely many pairs of basis
vectors are needed. The integrability assertion follows from
`xiSquareWeightIntegrable` since any strictly negative exponential absorbs
every fixed power of one plus Cartan length.
