# Orbital measures of a semiregular connected centralizer

`RankOneCentralizerMeasureStatement` concerns a theta-stable Cartan with a noncompact imaginary root $\alpha$ and a point $s$ on just the wall of $\pm\alpha$. It uses the normalized plane and Cayley Cartan of `SemiregularOrbitalDescentStatement`, with $[T,U]=-V$, $[T,V]=U$ and $[U,V]=T$. Let $L$ be the identity component of the centralizer of $s$ in the zero group. Give $(H\cap L)\backslash L$ and $(H'\cap L)\backslash L$ any two measures satisfying `IsCartanDescentMeasure`.

There must be nonzero complex constants $a,a'$ and an injective real linear map $j$ from $\mathbb R\times\mathbb C$ into the ambient algebra such that the following holds for every continuous compactly supported ambient test $F$, every $Y\in\mathfrak h\cap{}^0\mathfrak g$ and every real $t\ne0$. Set $K=Y-\operatorname{Im}\alpha(Y)T$ and $\phi(z)=F(K+j(z))$. The Lie algebra integrals `cartanDescentIntegral` at $K+tT$ and $\kappa Y+tV'$ equal respectively

$$
 a O_{(t,0)}(\phi),\qquad a' O_{(0,|t|)}(\phi),
$$

where $O$ is `rankOneNormalizedOrbitIntegral 1` from `HarrisShelstadRankOneOrbitalLimit`.

This internal comparison isolates the orbit-measure calculation of `SemiregularOrbitalDescentStatement`. The natural model sends the axial coordinate to $T$ and the plane to the span of $U,V$. The brackets describe rotations and boosts preserving $q(x,z)=x^2-|z|^2$. The connected orbits in question are a sheet at $t^2$ and the full level at $-t^2$, as in `rankOneOrbit_elliptic` and `rankOneOrbit_split`. Invariant measures on each transitive orbit are unique up to scale. Dilation by $t$ scales the fiber measure by $|t|$, canceled by the normalization, which motivates constants independent of $t$. This module states the comparison and does not prove it.
