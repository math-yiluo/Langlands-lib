# Separating finitely many coordinates of the idèle norm quotient

Let $Q$ be the idèle norm quotient of the quadratic extension given by a nonsquare $d$ of a number field, with quadratic character $\chi$. To sum over determinant labels in elliptic transfer one can isolate just the places at which local two-orbit formulas are available.

`Selection` records endomorphisms $p_i$ of $Q$ and elements $g_i$ indexed by $A$. The hypotheses are $\chi(g_i)=-1$, detection of the identity by $\chi$ on the image of each $p_i$, and $p_i(g_j)=g_i$ if $i=j$, $1$ otherwise. The subgroup `away` is $Q_0=\bigcap_i\ker p_i$. The coordinate `bit` is false for a trivial component and true otherwise. Since the sign takes only the values $\pm 1$, the sign of $p_i(q)$ is determined by this bit. Applying detection to a quotient proves `part_eq_iff`, so the sign also determines the whole component.

For finite $A$, `Selection.assemble` gives the equivalence of sets
$$Q_0\times\{0,1\}^A\longrightarrow Q,\qquad (x,b)\longmapsto x\prod_{i:b_i=1}g_i.$$
Indeed `part_insert` computes each component of the product. Dividing $q$ by the product for its own bits leaves `remainder` in $Q_0$. Conversely, multiplying the product by an element of $Q_0$ preserves its bits, and cancellation recovers that element. By multiplicativity `sign_assemble` gives $\chi(x)\prod_i(-1)^{b_i}$. In particular the sign on the complementary subgroup remains in the formula.

`mixed` constructs the data for an embedding $r$ into the real places with nonsquare real radicands and a finite set $S$ of finite places with specified local non-norms $u_v$. The respective generators insert $-1$ and $u_v$. The sign and detection hypotheses follow from `QuadraticDeterminantSigns` and `QuadraticDeterminantComponents`. The component identities use the single-place idèle formulas, injectivity of $r$ and distinctness of the places in $S$. The equivalence applies when the real index type is also equipped with a finite enumeration. No exhaustion of the nonsplit places is required.
