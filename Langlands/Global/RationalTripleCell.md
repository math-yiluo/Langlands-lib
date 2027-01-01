# Detecting a rational open cell at one archimedean place

`Langlands.Global.AdelicGroupPoints.RationalTripleCellStatement` gives the
rational factorization used to unfold translated compact tests. It is an
internal consequence of the dynamic triple cell open immersion and the
compatibility of coefficient extension with subgroup maps.

Let $G$ be smooth affine over a number field $F$. For a cocharacter $\chi$
let $V,Z,U$ represent the opposite unipotent, centralizer and unipotent
functors. Write $A$ for the value of the adelic ray of $\chi$ at one. The
statement asks for an injection into the principal subgroup of $G$ given by

$$
 (t,y,x)\longmapsto y^{-1} t x,
$$

where $t\in Z(F)$ and $y,x$ belong to the principal subgroups of $V,U$.
All factors use the designated subgroup maps. If $g$ is principal and, for
adelic $y,x$ and some $n\ge 0$, the image of $y^{-1} g x A^{-n}$ at a
single infinite place lies in the product $V(F_v)Z(F_v)U(F_v)$, then $g$
is in the image of the injection. The local condition can therefore be
imposed on all elements of the compact test to restrict the contributing
rational elements, without requiring any open cell condition at finite places.
