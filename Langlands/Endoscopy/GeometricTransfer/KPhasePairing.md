# Evaluations on two-term real complexes

This calculation connects the sign criterion of `KRealCoordinates` to cycle comparisons of the kind used in `KRealCycles`. The motivation is the relative transfer factor and separation of rows in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13. The following pairing is an internal construction. Its comparison with any specified transfer pairing requires further compatibility.

Write $X=[U\to V]$ for a Galois complex and $Y=[N\to M]$ for a real Weil complex. `RealPhase.Evaluations` gives multiplicative evaluations $L:U\times M\to\mathbb C^\times$ and $R:V\times N\to\mathbb C^\times$. The two differentials are adjoint. The action of complex conjugation $\sigma$ on $U,V$ is adjoint to the action of the odd element $j$ on $M,N$, respectively. For phase evaluation this latter action incorporates inversion.

For representatives $(a,b)$ and $(c,d)$, the formula for `value` is
$$
    L(a(\sigma),d) / R(b,c(j)).
$$
It is multiplicative in both variables. If the first argument is a boundary, the numerator becomes $L(u,d^{-1}j(d))$ and the denominator becomes $L(u,\partial_Y c(j))$, which agree for a cycle. The cycle equation in $X$ gives the corresponding cancellation for a boundary on the right. This defines `pairing`. Degreewise adjoint maps give naturality by substitution.

`variation` uses a dual cycle and a map into the kernel of the first differential. On a pushed cocycle the second coordinate is one, so only the numerator remains. If this evaluation is the phase at an anti-invariant character, `character` identifies the variation character with that of `KSignCharacter` on locally constant first cohomology.
