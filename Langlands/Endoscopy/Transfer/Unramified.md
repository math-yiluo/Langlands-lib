# Spherical matching via a common Satake image

`Langlands.Endoscopy.Transfer.Spherical.UnramifiedStatement` gives reductions for the two matching assertions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.6.4, p. 165. Use the [spherical levels, actions and units](Spherical.md) and the factor and compatible measures of [Matching](Matching.md) over a nonarchimedean local field of characteristic zero. Write $L_G h$ for `U.test h`, $R_G h$ for the right convolution `r h` with the inverse character twist, and $L_J k,R_J k$ for the two actions on the auxiliary unit $u$.

## Matching predicates

`UnitMatches` means that $u$ matches $L_G 1$. For spherical functions $h,k$ on the two groups, `PairMatches` requires

* equality $L_J k=R_J k$ as tests with central character,
* matching of $L_G h$ with $L_J k$,
* matching of $R_G h$ with $L_J k$.

`Compatible` imposes `PairMatches` for every $h,k$ such that $i(h)=j(k)$. The maps $i,j$ are unital complex algebra homomorphisms from the two spherical algebras to the same commutative complex algebra $C$. In I.6.4 one takes unramified data, hyperspecial levels, the unramified normalization of the factor and the two Satake transforms followed by restriction to the common endoscopic Frobenius fiber. The reductions below apply independently of how those homomorphisms are constructed. They do not assert `Compatible` for arbitrary maps, or deduce the spherical fundamental lemma from unit matching alone.

## Normalization and linear reduction

Assume convergence on both test spaces and choose one family of transversals for the rational source classes. Write $S_\delta$ for the normalized stable orbital integral and $T_\delta$ for the matching row with the supplied factor. `Normalized` retains equality of the two auxiliary tests and requires, on every ambient-regular row,

$$
 S_\delta(L_J k)=T_\delta(L_G h),\qquad
 S_\delta(L_J k)=T_\delta(R_G h).
$$

The statement identifies these conditions with `PairMatches` and gives the equivalences at $(1,1)$ and for all pairs with common image. Surjectivity of $j$ gives a complex linear lift $b$ with $j b=i$. Given any such lift, the full condition is equivalent to checking `Normalized` on

1. $(\ell,b\ell)$ for every mass-normalized double-coset indicator $\ell=1_{KxK}/\operatorname{vol}(K)$,
2. $(0,k)$ for every $k\in\ker j$.

This reduction uses the [spanning property of the indicators](../../Representation/Hecke/DoubleCosetSandwich.md) and the decomposition $(h,k)=(h,bh)+(0,k-bh)$. The second check accounts for all choices of lift.

Finally, `Compatible` implies unit matching and transfer along every algebra homomorphism $b$ with $jb=i$. For equal $j$-images the left auxiliary tests have equal stable orbital integrals on the specified rows. If $j$ is onto, these values descend uniquely to a linear map from $C$ to functions on those rows. At $i(h)$ the map gives both source expressions in the displayed equations. No equality of tests obtained from distinct lifts is required.
