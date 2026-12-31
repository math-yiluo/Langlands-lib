# The fixed split center and invariant characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, p. 425, project the ordinary height to the fixed space of the twisting automorphism. On p. 426 they characterize the height for the minimal Levi by pairing with invariant rational characters and taking logarithms of absolute values. `SplitCharacterDualityStatement` isolates the algebraic principle behind these two descriptions. It allows any field and any real additive functional on the group of rational characters.

Let $G$ be connected reductive and suppose some positive power of $\theta$ becomes inner over the algebraic closure. Then pullback $\tau$ by $\theta$ on rational characters has a common positive period. For any `SplitCenter θ` with inclusion $i:C\to G$, `splitEval` pairs the real scalar extension of $\chi|_C$ with a real cocharacter $v$ of $C$. For every additive $f:X^*_F(G)\to\mathbb R$ there is a unique such $v$ with
$$
  \langle\chi|_C,v\rangle=f(\chi)\qquad(\tau\chi=\chi).
$$

Only values on invariant characters enter the equations. Averaging over a period gives a functional invariant on the entire character group with these same values. The ordinary split component identifies its real cocharacter space with the dual of the real rational character space, and the twisted split component picks out the fixed subspace. This explains the extension to general $f$. The statement makes no integral surjectivity assertion for restriction of characters.
