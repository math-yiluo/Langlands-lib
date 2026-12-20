# Passing to the torus quotient in the relative Hasse kernel

`RegularTorusQuotientStatement` isolates the part of Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), Lemma 4.3.1, pp. 623–624, used for (9.6.3) in the regular case. Let $G$ be connected reductive over a number field $F$, with simply connected derived subgroup, and let $T\subset G$ be a maximal torus.

The statement asks for a torus $D$ and an fppf quotient $q:G\to D$ by $G_{\mathrm{der}}$, with restriction $p:T\to D$. It specifies an integral Galois equivariant isomorphism

$$X_*(T)/\operatorname{im}X_*(T_1)\simeq X_*(D)$$

inducing $p_*$ on cocharacters. Here $T_1$ is the preimage torus in the simply connected cover of the derived subgroup. These are the coordinates of (1.8.3), p. 616, underlying part (a) of the lemma.

For part (b) the required conclusion is that the fibre of $\ker^1(F,G)\to\ker^1(F,D)$ over the trivial class consists only of the trivial class. It follows that a locally trivial class of $T$ mapping to the trivial class of $D$ also maps to the trivial class of $G$. The statement does not require surjectivity on Hasse kernels.

The formulation uses `NumberFieldHasseKernel` and poses the result also for groups with factors of type $E_8$. The historical restriction in §4.2 on p. 623 is unnecessary for the trivial-fibre argument on p. 624 when the simply connected Hasse principle is available in all types. The corresponding Library result is `Langlands.GroupScheme.numberFieldHassePrinciple` of type `Langlands.GroupScheme.NumberFieldHassePrincipleStatement`. There is no additional reductive duality hypothesis.
