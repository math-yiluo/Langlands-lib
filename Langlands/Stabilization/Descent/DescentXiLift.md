# Central translations of a stable class in an auxiliary extension

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.8, pp. 827–829, introduce the stabilizer of the stable class of a rational lift $\epsilon_1$. Equation (3) counts that stabilizer using the two geometric component groups with Galois action.

`DescentXiLift` gives the group actions used in this calculation. Write $U$ for the preimage of $Z_{G'}(\epsilon)$ in the auxiliary group. Conjugation by $U$ acts on the fibre $X$ of the twisted space over $\epsilon$. Central translations by $C=C_1(\bar F)$ commute with it. Both actions respect $\Gamma$, and the chosen lift $e=\epsilon_1$ is fixed by $\Gamma$. For each $x\in U$ there is a unique $c\in C$ with $xe x^{-1}=ce$. This is the part of the central torsor property used here.

The quotient maps in the data are the component projections $U\to Q=\Xi_\epsilon$ and $U_e\to Q_1=\Xi_{\epsilon_1}$, where $U_e$ is the stabilizer of the lift. The hypotheses on their kernels express that the inverse image of the connected centralizer downstairs is the connected centralizer upstairs. The statement takes these geometric facts and the finiteness of $Q$ as inputs.

`stableFix` consists of rational central translations $c$ with a conjugator $x\in U$ taking $e$ to $ce$ and $x^{-1}\sigma(x)$ in that connected kernel for every $\sigma\in\Gamma$. This uses $x=u^{-1}$ in the converse on p. 829. Any such conjugator must project to the centralizer of $\epsilon$, since the two lifts lie over the same point.

`DescentXiLiftStatement` asserts that the projections induce an equivariant injection $i:Q_1\to Q$ and a displacement homomorphism $d:Q\to C$. It specifies both maps on representatives. Their image and kernel satisfy

$$
i(Q_1)=\ker d,\qquad i(Q_1^\Gamma)=Q^\Gamma\cap\ker d,\qquad d(Q^\Gamma)=\operatorname{Fix}(X'_1).
$$

In particular `stableFix` is finite and $|\operatorname{Fix}(X'_1)|\,|Q_1^\Gamma|=|Q^\Gamma|$. The fixed objects in this formula are components. A representative of a fixed component need not itself be rational.
