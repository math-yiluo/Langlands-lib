# Correcting a semilinear operator by a norm factor

`virtualWittNorm` uses `virtualWittOrbit` to transport the norm factor to an element $b$ of $K\otimes_{\mathbb Q}M$. The product $P_i$ of the first $i$ Witt Frobenius translates of $b$ satisfies $P_r=1\otimes g$. Indeed the comparison permutation reindexes the finite product after applying the embedding to coefficients. The product is a unit, so its first factor $b$ is a unit as well.

Set $T=A(b^{-1})D$. Then $A(b)T=D$, hence $T$ is injective. On pure tensors one checks $D A(t)=A(\sigma t) D$ by semilinearity and commutation with $M$. Additivity extends this to all tensors. Induction using $P_{i+1}=\sigma(P_i)b$ gives
$$D^i=A(P_i)T^i.$$
In particular $A(1\otimes g)T^r(L)=A(1\otimes g)L$, so $T^r(L)=L$ by injectivity of the action of this unit. The correction is linear and commutes with the given $C$-action, again by checking pure tensors. Thus $T$ is semilinear and still commutes with $C$. Apply `virtualWittDescent` to its periodic lattice and take the fixed subspace with the restricted action.
