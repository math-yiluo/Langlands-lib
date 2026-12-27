# Simply connected comparison maps on the real Levi components

Let $i,j$ belong to the support of a real K-Levi space. Choose Levi covers $B,D$ at $i,j$ respectively. A `LiftedComparison` $C$ gives an isomorphism $e$ from $M_j$ to $M_i$ over the algebraic closure and a cocycle $v$ in the simply connected cover at $i$ inducing its descent.

`KLeviChartStatement` asserts that exactly one isomorphism $s$ of the chosen simply connected covers lies over $e$. Put $U=\operatorname{Spec}(\overline{\mathbb R})$ and let $a\colon T\to U$ be a map of real schemes. Every such lift satisfies
$$
s_a(x)=\operatorname{Int}(a^*v_\sigma)\big(s_{\operatorname{Spec}(\sigma)\circ a}(x)\big)
$$
for each Galois element $\sigma$ and each section $x$ of the source cover on $T$. Both `Lifts` and `InnerSC` quantify over arbitrary test schemes. The target of the comparison is the component at $i$.

This is a consequence of functoriality of derived subgroups and uniqueness of simply connected covers applied to the comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.5, pp. 64–65, proof of (1). The explicit test-scheme formulation supplies the simply connected portion of `PureChart` for the chosen Levi groups.
