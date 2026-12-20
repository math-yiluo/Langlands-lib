# Testing topological nilpotence on the semisimple part

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.1, p. 141,
tests a Lie element $X$ on its semisimple part $S$. For every character of
the largest central torus of the centralizer of $S$, he requires positive
valuation of the differential evaluated at $S$.

`SemisimpleCharacterStatement` relates this criterion to `IsTopNilpotent`,
which asks for convergence of the powers of the differential to zero in
every matrix representation. Let $G$ be an affine group scheme over a
nonarchimedean local field $F$ of characteristic zero.

* For a closed immersion of affine groups $H\to G$, a Lie element of $H$
  passes the matrix test exactly when its image does.
* The matrix test has the same result for $X$ and $S$. If $G$ is smooth,
  there exists a maximal torus whose Lie algebra contains $S$.
* Suppose $G$ is locally of finite type and satisfies `WaldspurgerGroupBound`.
  Let $i:T\to G$ be a closed immersion of an affine commutative group that
  becomes a split torus over a finite extension $E/F$. Equip $E$ with a
  complete ultrametric field norm for which $F\to E$ is continuous. If
  $di(Z)=S$, then $X$ passes the matrix test exactly when
  $\|d\chi(Z)\|<1$ for every character over $E$. In that case
  $\|d\chi(Z)\|^{p-1}<\|p\|$ for each such character, where $p$ is the
  residue characteristic.

The last assertion applies to any such torus containing $S$ in its Lie
algebra, including the central torus used in §4.1 when supplied with these
data. The stronger radius estimate comes from the torus bound of
`TorusExponentialStatement`.
