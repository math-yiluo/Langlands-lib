# Doubling in split rank one

`TripleAOneStatement` specializes the terminal coroot rule of Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §1.7, p. 14, case $(B_n,C_n)$ (`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`). In his numbering
$$
j_*(\check\alpha_{1,j})=\check\alpha_{2,j}\quad(j<n),\qquad
j_*(\check\alpha_{1,n})=2\check\alpha_{2,n}.
$$
At $n=1$ only the second rule remains. The inverse would give the factor $1/2$. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I, III.6.1, p. 376, cases (1)–(3) (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`), list the distinct $B,C$ cases for $n\ge 2$. In rank one this is the identity case up to positive rescaling. The statement below is a derived check that keeps the scale visible.

Use the common split simply connected $A_1$ model $\mathrm{SL}_2$ for $\mathrm{Spin}_3$ and $\mathrm{Sp}_2$. The Spin notation here denotes the split simply connected group of type $B_1=A_1$ by this choice of model. There is no separate comparison with a Clifford algebra construction. The special linear group is the actual group scheme `GroupScheme.SpecialLinear.groupScheme (Fin 2)`. The statement includes an isomorphism from the binary symplectic group scheme, as in `GroupScheme.SpecialLinear.BinarySymplectic.symplecticIso`.

Over a characteristic-zero field $F$ with algebraic closure $K$, the statement asks for a pinned realization $A$ of this group and a [triple](Triple.md) from $A$ to itself with `Isogeny.homothety` of ratio $2$, the identity identification of signed roots and constant scale $b=2$. On the geometric torus Lie algebra the map must be $X\mapsto 2X$. On [regular semisimple stable classes](TripleClasses.md) it must induce the bijection
$$
 C\longmapsto 2C=\{2V\mid V\in C\}.
$$
Precisely, two rational Lie elements $Y,Z$ must correspond if and only if some regular stable class $C$ contains $Y$ and $2C$ contains $Z$. This formulation tests the whole stable class, allowing distinct rational conjugacy classes in it.
