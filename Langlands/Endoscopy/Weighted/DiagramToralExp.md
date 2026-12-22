# Restricting the geometric graph to a maximal torus

This is a derived form of the subgroup compatibility in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.1, p. 141. It is
designed for the torus of the endoscopic centralizer in §§5.3–5.4,
pp. 151–152. The Lie vector in this torus can come from conjugating
a rational logarithm by a geometric point.

Let $G$ be connected reductive over a characteristic zero nonarchimedean
local field $F$, let $i:T\to G$ be a maximal torus and let $K$ be
the separable closure of $F$. Suppose that $X\in\mathfrak t(K)$ and
$g\in G(K)$ satisfy `DiagramExpPair G (di X) g`.
`DiagramToralExpStatement` asks for $t\in T(K)$ with $i(t)=g$ and
`DiagramExpPair T.toGrp X t`. It also asks for one function $f:K\to K$
with $f(0)=1$ such that for every geometric character $\chi$ of $T$,
$$
  \sum_{m\ge 0}\frac{z^m}{m!}=f(z)=\chi(t),
  \qquad z=d\chi(X).
$$
`diagramGeometricValue` evaluates the character after changing the base
of the torus to $K$. The series condition uses `HasSum` for the local
topology and is imposed only at the indicated differentials.

The geometric input makes it useful to distinguish three steps. The
torus fixes its Lie vector, so equivariance forces the exponential
into its centralizer, which is the torus itself. To restrict the graph
one can use the fact that each representation of a closed subgroup
is a subquotient of a restricted representation. Both the divided
power sums and the scaled limits commute with the intertwining maps.
Finally, each geometric character occurs as a weight after base change
of some rational torus representation. Evaluating the series on a
nonzero weight vector gives the scalar equality. Uniqueness of the
sum makes the value independent of the character at a given $z$.
The graph hypothesis supplies convergence, so this statement requires
no additional inequality on the residue characteristic.
