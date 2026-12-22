# The central character on rational central units

`CentralUnitCharacterStatement` gives the character identity needed for
Arthur's sum over central unit orbits in *A stable trace formula I.
General expansions*, §2, pp. 29–30, (2.6). It is a consequence of the
level description in `Descent.CentralUnits` and automorphy.

Let $F$ be a number field, $G$ a global $K$-group, $Z$ its prescribed
central torus and $\zeta$ an automorphic character of $Z$. Suppose the
finite set $S$ contains all archimedean places and $\zeta_v$ is trivial
on elements lying in compact subgroups of $Z(F_v)$ for every $v\notin S$.
Fix a component $i$ and levels $K$ hyperspecial outside $S$. Then
\[
  z\in Z(F),\quad i_Z(z)_v\in K_v\quad(v\notin S)
  \quad\Longrightarrow\quad
  \zeta_S(z_S)=\prod_{v\in S}\zeta_v(z_v)=1,
\]
where $i_Z$ denotes the embedding into the component. The level condition
is `z ∈ Descent.centralUnits S (Z.embed i) K`. Only finite places occur
outside $S$, so the hypotheses give compactness there. The conclusion
concerns the product on $S$ and allows nontrivial individual factors.
