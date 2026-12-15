# Irreducible restriction to the kernel of a sign character

`Langlands.Archimedean.indexTwoSignRestriction` proves
[`IndexTwoSignRestrictionStatement`](IndexTwoSignRestrictionStatement.md).
Let $R$ be an irreducible unitary action on a complex Hilbert space $V$ and let
$H=\ker\chi$ have index two in the group $D$. The restriction $R|_H$ is
irreducible exactly when $R$ is inequivalent to $\chi\otimes R$.

## An irreducible restriction rules out a self-twist

Suppose $R|_H$ is irreducible and a continuous linear equivalence $e$ satisfies
$eR(g)=\chi(g)R(g)e$ for every $g\in D$. Since $\chi$ is trivial on $H$, the
bounded operator underlying $e$ commutes with $R|_H$. By
[`exists_eq_scalar_of_unitary_commute`](UnitaryCommutant.md), $e$ is scalar,
so it commutes with every $R(g)$. Choose $g\notin H$ and $x\ne 0$. The vector
$R(g)e(x)$ is nonzero by injectivity of $e$ and preservation of the inner
product. Comparing the two formulas for $e(R(g)x)$ and cancelling this vector
gives $\chi(g)=1$, contrary to the choice of $g$.

## A reducible restriction gives a reflection

Let $W$ be a nonzero proper closed $H$-invariant subspace. Its orthogonal
reflection $S=2P_W-I$ is a linear isometry with inverse itself, hence a
continuous linear equivalence. For $g\in H$,
[`starProjection_commutes_of_invariant`](GKHilbertIrreducibility.md) gives
$P_WR(g)=R(g)P_W$, so $SR(g)=R(g)S$.

For $g\notin H$, the index condition gives $g^2\in H$. Thus $\chi(g)^2=1$
and $\chi(g)\ne 1$, so $\chi(g)=-1$. By
[`map_eq_orthogonal_of_index_two`](UnitaryIndexTwoSplitting.md),
$R(g)W=W^\perp$. If $z\in W^\perp$, write $z=R(g)w$ with $w\in W$ to see
that $R(g)z=R(g^2)w\in W$. For $x=y+z$ with $y\in W$ and $z\in W^\perp$,
reflection therefore gives

$$
S R(g)x=-R(g)y+R(g)z=-R(g)Sx.
$$

In both cosets $SR(g)=\chi(g)R(g)S$. Inequivalence to the twist excludes such
a subspace $W$, and $V$ is already nonzero by irreducibility of $R$.
