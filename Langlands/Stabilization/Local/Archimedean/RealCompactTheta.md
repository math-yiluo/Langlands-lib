# The two real compact theta recursions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.9, printed p. 1080, IX.5.11, pp. 1081–1082, and IX.5.12, pp. 1082–1083. Fix Haar measures, so that each tensor with a measure line is expressed in its chosen frame.

For a fixed bottom Levi $\tilde M$, take the finite partially ordered set of Levis above it. The input `Tests` at $G$ models the smooth compact bi-$K$-finite tests with regular orbital forms, and its quotient is $I(\tilde G(\mathbb R),\omega,K)$. The array `C.cφ` is the compact constant term of IX.5.8, with orbital projection on the diagonal and zero outside the order. Take $V=I_{ac}(\tilde M(\mathbb R),\omega,K^M)$. For either leading row $\Phi$ the formula on tests is

$$T^G_M(f)=\Phi^G_M(f)-\sum_{L<G}\overline T^L_M({}^c\phi^G_L(f)).$$

The formula uses `rationalTheta` from [RationalTheta](RationalTheta.md) with the compact array of IX.5.8. The leading term $\phi^{rat,G}_M$ gives ${}^c\theta^{rat,G}_M$, and $\phi^G_M$ gives ${}^c\theta^G_M$. Here $\overline T$ is `CompactSystem.compactTheta`, computed using linear representatives. The assertions are algebraic and hold for any such array and target modules.

`RealCompactThetaStatement` gives four results.

1. `KillsOrbitalKernel` at $G$ is equivalent to $\overline T^G_M([f])=T^G_M(f)$ for every test. This criterion isolates the vanishing required in IX.5.14.
2. Assuming this vanishing at lower ambient Levis and the two parabolic transformation formulas `RationalConjugation`, $T$ kills the specified differences. In IX.5.9 these are $f\star h-h_\omega\star f$, with $h_\omega(g)=\omega(g)h(g)$ and the same Haar measure on both sides. This assertion does not deduce orbital descent from convolution equivariance.
3. Under the same lower vanishing, uniform bounds on the compact types of $\Phi$ and ${}^c\phi$ imply a uniform bound on those of $T$. The subspaces `types` correspond to finite sets of input types. Each lower quotient bound is for the **image** of such a subspace. `out` on $V$ is monotone under inclusion of finite sets. The conclusion applies before descent at $G$.
4. Given $\Phi^G_M=\sum_L\theta^{rat,L}_M\phi^{rat,G}_L$, the expanded ordinary-to-rational relation of IX.5.12 (2), one has on tests

   $$ {}^c\theta^G_M(f)=\sum_L\theta^{rat,L}_M({}^c\theta^{rat,G}_L(f)). $$

   The spaces `W L` represent the almost compact invariant quotients. Include the identity on the diagonal and extend by zero off the order. The formula uses the same compact array and linear representatives on both sides. It requires no kernel condition, so it can be used in the argument for vanishing.
