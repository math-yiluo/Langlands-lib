# Reflection on presented archimedean Weil representations

`ArchimedeanDualStatement` interprets the epsilon product of
`ArchimedeanProductStatement` on actual continuous finite-dimensional Weil
representations. This is the determinant identity used for opposite weights
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A.6, proof of Lemma A.6.1, p. 154, extended from the central point
to reflected arguments.

Fix a presentation $P$ of $V$ by character blocks over $\mathbb C$ or by
character and induction blocks over $\mathbb R$. Let $V^\vee\simeq W$ be an
invertible intertwiner of Weil representations. There is a presentation
$Q$ of $W$ with the inverse characters in the same order, inverting the
inducing character on every induced block. With this $Q$ one has
$$
 \epsilon(P,a,c,s)\epsilon(Q,a,c,1-s)=\det V(u)
$$
for all $s$ and all additive character scalars $a$ and positive Haar scales
$c$ satisfying the indicated normalization. Over $\mathbb C$ the scale is
$c=\|a\|$ and $u=-1$. Over $\mathbb R$ one has $c^2=|a|$ and $u=j$, whose
abelian coordinate is $-1$. The determinant on the right is computed on
the original space $V$. Existence of $P$ is an input. Independence of
arbitrary presentations is outside this assertion.
