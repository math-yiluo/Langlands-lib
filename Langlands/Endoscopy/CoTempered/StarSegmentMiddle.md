# The middle grade for arbitrary inducing rank

Fix Jacquet data $D$ over a local field and a general linear representation $S$ of rank $n$. Let $L$ be the output Levi of GL rank $k=D.\mathrm{rank}(\rho)$ with residual group $R$. Fix an input irreducible $b$ of a group $H$.

`SegmentImage` describes a representation $C$ of the Levi of $L$. For a listed lower Levi $P$ of $H$ of GL rank $k$ with residual group $M$, let $J$ be the normalized Jacquet module of the model of $b$. The radical of $P$ is a limit of compact subgroups and $J$ is admissible of finite length. There is a listed Levi $N$ of $R$ of GL rank $n$ with residual group $M$. The representation $C$ is equivalent to the image of $J$ under a functor preserving zero morphisms and short exact sequences of intertwiners. On each occurring tensor of an admissible irreducible GL representation with a residual model, the functor keeps the GL factor and replaces the residual model by normalized induction along $N$ with $S$.

`StarSegmentMiddleStatement` assumes this description and the actual induction columns for $S$ in an operator $A$. It concludes `SegmentBlocks`. There is a block expansion of the lower Jacquet module such that the corresponding blocks for $C$ have the same GL factors and residual constituent vectors $A v_j$ for the input vectors $v_j$.

This is the refinement of the lower Jacquet contribution in the calculation of derivatives of segment inductions in AGIKMS §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. The two ranks $k$ and $n$ are independent. The existence and simple-factor action of the functor are hypotheses.
