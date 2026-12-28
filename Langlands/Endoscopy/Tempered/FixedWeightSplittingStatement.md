# Rational splitting at the zero weight

`Langlands.Endoscopy.Tempered.FixedWeightSplittingStatement` isolates a descent step for the torus and root-space decomposition in the proof of AGIKMS, Appendix D, Lemma D.3.1 (arXiv:2410.13504v3, p. 187). The general linear algebra assertion is derived from the need to evaluate the two parts of a geometric orthogonal sum over the ground field.

Let $K/F$ be a field extension. A $K$-space $L$ is the internal direct sum of subspaces $U_\alpha$ indexed by an additive group $X$. The finite Galois root set $R$ for the action $\rho$ on $X$ contains the support away from zero. For each $F$-automorphism $\sigma$ of $K$, an additive equivalence $\tau_\sigma$ of $L$ sends $U_\alpha$ into $U_{\rho(\sigma)\alpha}$. An injective $F$-linear map $\iota$ from $V$ has image the common fixed points and its image spans $L$ over $K$.

The preimages under $\iota$ of $U_0$ and $\sum_{\alpha\in R} U_\alpha$ are complementary $F$-subspaces of $V$. Their images span the respective geometric summands over $K$. The assertion allows zero summands, and requires neither Lie brackets nor a bilinear form. The fixed-point and spanning hypotheses still need verification in any application.
