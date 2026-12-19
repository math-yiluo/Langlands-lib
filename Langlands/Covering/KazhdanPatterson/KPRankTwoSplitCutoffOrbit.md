# Unfolding one rational conjugacy class on a compact cutoff

Let $G$ be a locally compact second countable Hausdorff group, $\Gamma$ a discrete subgroup and $\delta\in\Gamma$. Write $Z$ for the centralizer of $\delta$ in $G$ and $L=\Gamma\cap Z$. For a compactly supported continuous complex test $u$ put $f(Zg)=u(g^{-1}\delta g)$. The function `rationalOrbitSeries` on $\Gamma\backslash G$ is the periodization

$$
 P_f(\Gamma g)=\sum_{x\in L\backslash\Gamma} f(Zxg)
$$

using the quotient representatives of `LeftCosetSpace.periodization`.

Let $C\subset\Gamma\backslash G$ be compact. The support of $F(Lg)=\mathbf 1_C(\Gamma g) f(Zg)$ lies in a compact set. Indeed, choose a compact lift $S$ of $C$. Only finitely many rational conjugates $a=x^{-1}\delta x$ can have $u(y^{-1}ay)\ne 0$ somewhere on $S$, by `finite_twistedSupport` with the identity twist. Choose one conjugator $r(a)$ for each. Writing $g=xy$ with $y\in S$ gives $x r(a)^{-1}\in L$, so the images of the finitely many $r(a) S$ suffice. Measurability and the uniform bound on $u$ now give integrability for any quotient measure finite on compact sets.

For measures compatible with the same two-sided Haar measure on $G$ and counting measures on the discrete subgroups, `integral_rationalOrbitSeries` shows that $P_f$ is integrable on $C$ and

$$
 \int_C P_f\,d\nu_\Gamma=\int_{L\backslash G} F\,d\nu_L.
$$

Uniqueness of compatible measures reduces this to `LeftCosetSpace.integral_periodization_eq`. The cutoff is constant along each rational orbit, so the periodization of $F$ is exactly the restriction by the indicator of $C$.
