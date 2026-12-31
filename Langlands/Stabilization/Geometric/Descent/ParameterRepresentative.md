# A rational representative and its full centralizer

For the component factor of James Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 40–41, Proposition 3.1(iii), a point in a geometric torus must be compared with a rational representative. The following construction isolates the data used by that comparison over an extension $\Omega/F$ in characteristic zero.

For $Q$ connected reductive over $F$, $y\in Q(F)$, a group $H$ over $\Omega$, a map $i:T_\Omega\to H$ and $z\in H(\Omega)$, `RationalRepresentative` supplies an isomorphism $Q_\Omega\simeq H$ carrying $y$ to $z$. The pullback of $i$ must descend modulo conjugation by the neutral centralizer of $y$ in the sense of `DescendsModuloNeutral`. In `of_rational` the isomorphism is the identity and the torus map comes from $F$. Existence of a representative for an arbitrary geometric point is a separate question.

When $H$ is connected reductive, `fullIso` uses `centralizerIso` and the equality of points to compare the base change of the full centralizer of $y$ with the full centralizer of $z$. It intertwines both inclusions. The induced `components` is an isomorphism of quotients of $\Omega$-points by neutral points.

`ComponentAction.map_iso` takes a normalizing representative across a commuting square. Applying it to the inverse square gives the converse. Thus `action_iff` compares normalizers acting through $i$ and its pullback with the same automorphism of $T_\Omega$. Using `DescendsModuloNeutral.transport` between the two directions proves `conjugate` for every coefficient automorphism over $F$.
