# Forming product tests at a finite place

Arthur, *The endoscopic classification of representations*, §3.5, p. 163, (3.5.12), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 99, (4.3.31), use a product $f_v f^v$ in one distinguished member. `FiniteSlicesStatement` establishes the [slice closure condition](PlaceTests.md) at a finite place from the structure of the [Hecke datum](Hecke.md).

Write $[x,y]_v$ for `splice v x y`, the adelic point taking the coordinate of $x$ at $v$ and those of $y$ elsewhere. `Separated` requires that this operation preserve the specified central subgroup $X$ and commute with $\theta$. For instance, these conditions hold with trivial $X$ and identity twist. No product decomposition of the fixed compact subgroups is assumed.

Assume `PlaceTestsStatement` and `Separated` at a finite place $v$. For locally symmetric tests $f,g$ and any adelic $x,y$ the function
$$
 t\longmapsto f([t,y]_v)\,g([x,t]_v)
$$
belongs to the same locally symmetric space. Its Hecke bound can be chosen uniformly in $x,y$ and in $f,g$ with specified bounds, retaining the infinite coefficient space of $g$. Thus `Splits` holds for the whole spans of local and complementary slices.

This is a pointwise product without measure factors. The inverse central character occurs once since the central element $z$ factors as $[z,1]_v[1,z]_v$. The compact support condition is modulo the same subgroup $X$. The restriction to finite $v$ lets the entire archimedean variation remain in one factor.
