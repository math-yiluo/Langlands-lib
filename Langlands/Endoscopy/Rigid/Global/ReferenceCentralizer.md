# The centralizer of a rational section

The reference calculation in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), proof of Proposition 4.4.1, uses a single rational quasi-split element and its centralizer at every place. This gives a reason to pass from a condition on geometric points to one on the centralizer scheme.

For a group scheme $G/F$, a section $x$ and a field extension $K/F$, `sectionPoint` is the Galois-fixed point obtained by extension of coefficients. It commutes with group scheme maps. Membership in its group-theoretic centralizer is equivalent to membership in the functorial centralizer evaluated on $\operatorname{Spec}K$.

Suppose $F$ has characteristic zero, $K$ is algebraically closed, $G$ is affine and locally of finite type, and $i:T\to G$ is a closed subgroup with $T$ commutative. If the centralizer in $G(K)$ is contained in $i(T(K))$, `centralizer_le_of_sectionPoint` gives the containment of subgroup functors. The closed centralizer is affine and locally of finite type, hence smooth by Cartier's theorem and reduced. Its geometric points therefore detect factorization through the closed immersion $i$ by `SplitExistence.range_le_of_extPoints`.

`sectionPoint_centralizer_eq` then applies over any extension field. Indeed, the subgroup contains the section, so commutativity gives the reverse containment on all tests. Evaluation yields the required equality of groups of points.
