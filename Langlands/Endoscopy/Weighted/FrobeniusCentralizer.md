# Degree-zero lifts of Frobenius-fixed centralizer classes

`FrobeniusCentralizer` gives a group-theoretic calculation of the finite
factor in `CentralizerClassMass`. Let $J$ be a commutative group with
endomorphism $F$, and put $\partial x=x/F(x)$. Let $R$ be an $F$-stable
principal subgroup contained in a degree-zero subgroup $D$. Assume that
$D\ker\partial=J$, so that each degree has a fixed representative. Write

$$
T=D\cap\ker\partial,\qquad B=D\cap\partial^{-1}(R).
$$

`fixed` is $T$ and `lifts` is $B$. The latter contains $R$ and $T$. The
map `coinvariantMap` is the homomorphism $R/\partial R\to J/\partial J$
induced by inclusion. Denote its kernel by $H$.

The quotient group kernel formula gives
$|H|=[R\cap\partial J:\partial R]$. Every element of $R\cap\partial J$
has a preimage in $B$, since multiplying any preimage by a fixed element
can arrange degree zero. This proves `map_lifts`. Pulling back the index
along $\partial$ now gives `kernel_index`, namely $[B:RT]=|H|$. Here the
inverse image of $\partial R$ in $B$ is $R(\ker\partial\cap B)=RT$ by the
modular law.

For a subgroup $K\le T$, the same law gives $(RK)\cap T=(R\cap T)K$.
Multiplication of indices along $RK\le RT\le B$ proves `class_index`,

$$
[B:RK]=|H|\,[T:(R\cap T)K].
$$

Suppose $H$, $T/(R\cap T)K$ and $R\cap K$ are finite. In `quotient` we
use $B$ as the acting group, $R$ as its rational subgroup and $K$ as its
compact subgroup. With a singleton multiplicity set `quotient_factor`
gives the factor

$$
|H|\,\frac{[T:(R\cap T)K]}{|R\cap K|}.
$$

This derives the multiplicity from the index of principal classes in the
lift group. The calculation uses only subgroup data and does not require a
topology or prove the finiteness assumptions for adelic groups.
