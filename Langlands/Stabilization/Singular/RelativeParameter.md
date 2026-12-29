# Relative regularity and the dual parameter

This is a consequence of the root criterion of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §3.1, p. 378, expressed on a common rational torus. It relates the criterion to restriction from the invariant dual centre.

Work over a characteristic-zero field $F$ with algebraic closure $L$ and absolute Galois group $\Gamma$. Let $G,I,H$ be connected reductive groups over $F$. A maximal torus $i:T\to G$ and $t\in T(F)$ are given. The closed subgroup $c:I\to G$ represents the full centralizer of $i(t)$ and $a:T\to I$ satisfies $c\circ a=i$. In particular connectedness of this centralizer is a hypothesis.

Take a $\Gamma$-fixed character $s:X_*(T_L)\to\mathbb C^\times$ and a maximal torus $j:T\to H$ satisfying `IsEndoscopicEmbedding`. Thus on the common lattices, the root and coroot pairs of $H_L$ are exactly those pairs $(\alpha,\alpha^\vee)$ of $G_L$ for which $s(\alpha^\vee)=1$. The fixed characters here and below use the natural Galois actions on geometric cocharacters and their quotients by the respective coroot lattices.

`RelativeParameterStatement` asserts that there is a unique element of $Z(\widehat H)^\Gamma$ restricting to $s$ and that the following three conditions are equivalent.

* `IsGeometricallyRelativelyRegular` holds. After base change to $L$, every root of $G$ outside the root set of $H$ takes a value different from one at $t$.
* The geometric pairs of $I$ on $a$ are exactly those of $H$ on $j$ with $\alpha(t)=1$.
* A unique element of $Z(\widehat I)^\Gamma$ restricts to $s$.

The fixed dual centres are realized as invariant complex characters of the algebraic fundamental groups. This criterion concerns a fixed representative $s$ on the torus. It does not assume a choice of an element of the dual centre of $I$. The subsystem on the $H$ side is specified by evaluation of roots, without requiring connectedness of the centralizer in $H$.
