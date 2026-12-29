# Local additive Haar measure under homothety

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.5.7, p. 700, use invariance of the product of Lie centralizer measures under rational dilation. `NonstandardCentralizerScaleStatement` gives the local factor entering this calculation.

For every place $v$ of a number field and $a\in F_v^\times$, `scaleNorm v a` is the positive real $|a|_v$ represented as a nonnegative real. The modulus is that of `Local.modulus`, with multiplicity two at a complex place. Let $L$ be any $F_v$-linear subspace of the Lie algebra of a `LocalPin` at this place. For each additive Haar measure $\mu$ on $L$ the pushforward by multiplication by $a$ satisfies

$$
 (x\mapsto ax)_*\mu = (|a|_v^{\dim_{F_v} L})^{-1}\mu.
$$

The inverse occurs because a pushforward evaluates the original measure on preimages. The Lie centralizer `centralizerLie` is an instance of $L$. To obtain the global cancellation one still has to combine the local factors with a common dimension and the product formula.
