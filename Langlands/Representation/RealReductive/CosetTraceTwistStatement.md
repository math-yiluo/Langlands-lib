# Changing an extension in an integrated coset trace

`Langlands.RealReductive.CosetTraceTwistStatement` is the analytic implication used to pass a character twist through integration on a coset. The module states the general result and proves a conditional specialization for the component sign.

## Formula

Let $G$ be a group with a topology and let a group $A$ act on it by automorphisms. Let $P,Q$ be representations of $G\rtimes A$ by bounded complex-linear operators on Hilbert spaces $V,W$ respectively. Let $\chi$ be a complex multiplicative character of the semidirect product. Suppose $e:V\to W$ is a continuous linear equivalence with

$$Q(p)e=\chi(p)eP(p).$$

Write $\pi,\sigma$ for the restrictions of $P,Q$ to $G$. Take a subgroup $H\subset G$ with its Borel measurable structure and a measure $\mu$ on $H$. Fix a test $f:G\to\mathbb C$ and $a\in A$, and put $f_\chi(g)=\chi(g,1)f(g)$. Assume `HasTraceOn` for $\pi$ on $H$ at $f_\chi$ for some trace value. This means that the vectorwise Bochner integrals exist and represent a trace-class operator $T$.

The conclusion gives `HasTwistedTraceOn` for both restrictions, with component operators $P(1,a)$ and $Q(1,a)$. For some $c\in\mathbb C$ the trace of the $P$ integral at $f_\chi$ is $c$ and that of the $Q$ integral at $f$ is $\chi(1,a)c$. Both statements include integrability on each vector and trace class. This works with different Hilbert spaces, even in different universes. All integrability needed as input is part of the ordinary trace hypothesis. In particular the general statement requires no separate smoothness assumptions on $f$ or $\chi$.

The operator calculation motivating this statement starts with $T P(1,a)$ and transports it to $\chi(1,a)e T P(1,a)e^{-1}$. The order comes from $(g,a)=(g,1)(1,a)$. Bounded linear maps pass through Bochner integrals, and the trace comparison uses the ideal property and cyclicity. No trace of a pointwise representation operator is used.

## Two applications

* `CosetTraceTwistStatement.of_sign` assumes the general statement. It pulls a character of $A$ back along `SemidirectProduct.rightHom`. Its value on $(g,1)$ is one, so the modified test simplifies to $f$. When its value on $a$ is $-1$, the resulting trace is $-c$. This is the trace sign in the even orthogonal comparison. The simultaneous sign in the dual label cancels it.
* For a character of $G$ invariant under the component action and extended trivially on $A$, the multiplier outside the integral is one. The twist of the representation then amounts to multiplying the test by the original character. This is the distributional direction of the spectral multiplier in the change of principal L-embedding.

These are derived comparisons for Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, (ECR) and items (5)–(6) on p. 196, and E.4–E.5, pp. 199–201, especially the Whittaker extension after Lemma E.5.2. Source `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. For integration on the whole connected algebraic group's real points take $H=G$ and transport Haar measure by $g\mapsto(g,a)$. The packet equivalence, ordinary trace-class theorem and matching of transfers remain separate inputs.
