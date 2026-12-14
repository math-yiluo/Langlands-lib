# Computing the rank-one multipliers

`Langlands.RealReductive.sl2RootSwitch` proves `Sl2RootSwitchStatement`. If the third iterated bracket of $X$ with $Y$ vanishes, evaluate the exponential series for $\operatorname{ad} X$ at $Y$ in basis coordinates. Every term of degree at least three vanishes. This gives

$$
\exp(\operatorname{ad} X)Y=Y+[X,Y]+\tfrac12[X,[X,Y]].
$$

Apply this identity to $X=sE$. It gives $x(s)Y=Y-saE$ when $[Y,E]=aE$ and $x(s)F=F+sH-s^2E$ by the triple relations. Applying it also to the reversed triple $(-H,F,E)$ permits explicit composition of $w=x(-1)\exp(\operatorname{ad} F)x(-1)$. The result sends $E$ to $-F$, $F$ to $-E$, and $Y$ to $Y-aH$ when $[Y,F]=-aF$ as well.

Substituting these identities gives the two multipliers. For the reciprocal choice, the coefficients of $H$ and $E$ cancel by $s s^{-1}=1$, leaving $s^2 F$ and $Y+saF$ respectively. For the other choice direct expansion gives $F$ and $Y$ even at $s=0$.
