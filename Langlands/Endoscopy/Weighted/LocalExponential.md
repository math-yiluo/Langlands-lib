# Exponentiation over a local field

`LocalExponentialStatement` states the bijection used in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.1, p. 141.
For a connected reductive group $G$ over a characteristic-zero nonarchimedean
local field $F$, every topologically nilpotent $X$ has a unique exponential
in $G(F)$. Its $p^n$-th powers tend to one in the rational point topology,
where $p$ is the residue characteristic. Conversely, every point with this
limit is the exponential of a unique topologically nilpotent $X$.
This file states the bijection. It contains no proof or assertion of continuity
of the two maps.

## Bound

Write $e=\operatorname{ord}_F(p)$ for the absolute ramification index.
`WaldspurgerBound` asks for $p>de+1$ and $p>me+1$ for every positive $m$
with $\varphi(m)\le r$. Thus for positive rank it tests both entries in
$N(G)=\max(\dim G,\psi(\operatorname{rank} G))$ of Waldspurger,
*L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, §4.3 (3), manuscript p. 48, where $\psi$
maximizes $m$ under this totient constraint. At rank zero the second test
is empty. `WaldspurgerGroupBound` takes $d$ to be the dimension of the
Lie algebra and tests $r$ on the dimensions of all split subtori after
base change to the algebraic closure. This includes a maximal torus.
Smoothness identifies the Lie dimension with the group dimension.

## Matrix formulation

`IsTopNilpotent` asks that $(d\rho(X))^m$ tend to zero in each algebraic
matrix representation over $F$. `IsLieExponential` specifies the graph by
requiring

$$\rho(g)=\sum_{m\ge 0}\frac{(d\rho(X))^m}{m!}$$

with convergence in each such representation. The differential is on the
kernel of reduction from dual numbers, and $\rho(g)$ uses the same
representation on rational points. This makes sense independently of a
choice of faithful embedding or a norm bound on the matrix entries.

These are derived formulations. In §4.1 the nilpotence test is positivity
of the valuations of character differentials on the semisimple part.
To see the relation, pass to a finite splitting field for the torus containing
that part and triangularize on each weight space. Matrix powers tend to zero
exactly when every eigenvalue has positive valuation. Those eigenvalues are
the weight differentials evaluated on the semisimple part, and the weights
of a faithful representation generate the character lattice of the torus.
For the exponential the semisimple part gives the scalar exponential on each
weight space and the commuting nilpotent part contributes a finite polynomial.
This explains the use of every representation even though the bound involves
only $G$. See *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, §4.3 (2)–(3) and Appendix B,
manuscript pp. 77–81, especially the matrix formula on p. 79. The comparison
with the character test is not a separate conclusion of the Lean statement.
