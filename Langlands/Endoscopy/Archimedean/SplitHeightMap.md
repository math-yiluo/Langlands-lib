# Transport and projection of real heights

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, pp. 425–427, use Weyl transport of real heights and projection from a minimal Levi to a larger one. `SplitHeightMapStatement` isolates a common consequence of the invariant character formula on p. 426. It is a derived statement about group heights. The additive constants required for heights on spaces are a separate issue.

Let $f:G\to H$ be a homomorphism of real group schemes with automorphisms $\theta$ and $\beta$. Suppose $H$ is connected reductive, $\beta$ has finite geometric outer order and $f\theta=\operatorname{Int}(y)\beta f$ for a real point $y$ of $H$. Fix split centers $C,D$ for the two automorphisms. There is a unique real linear map $P$ between their real cocharacter spaces satisfying `IsHeightMap`. This means that for every $\beta$-invariant rational character $\chi$ of $H$, the pullback $f^*\chi$ is $\theta$-invariant and
$$
  \langle\chi,Pv\rangle=\langle f^*\chi,v\rangle.
$$

Consequently $P$ takes the height of $x$ to the height of $f(x)$ for any two group heights satisfying `IsSplitHeight`. If a map $u:C\to D$ of the tori realizes $f$ on the centers, $P=u_*$. In the other direction, if a map $j:D\to C$ composed with the inclusion of $C$ and $f$ gives the inclusion of $D$, then $Pj_*=1$. Both conclusions are conditional on the indicated torus maps. Composing $P$ with a second map satisfying `IsHeightMap` gives the same character formula for the composite homomorphism.
