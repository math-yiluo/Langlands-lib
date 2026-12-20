# Compatible Haar measures for a split principal orbit

`Langlands.Endoscopy.SplitBC.SplitOrbitPatchStatement` combines the small orbit calculation and square dilation used to normalize the regular nilpotent term in the setting of [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3).

Let $G$ be split symplectic or split odd special orthogonal of rank $n$ over a nonarchimedean local field $F$ of characteristic zero. Write $Y$ for a linear combination of the negative simple root vectors in $\mathfrak g$ with every coefficient nonzero, and $H$ for its stabilizer under conjugation. Use the module topology on the Lie algebra, Borel structures on $\mathfrak g,G,H,H\backslash G$ and measurable multiplication on $H$. Fix a two-sided Haar measure $\mu$ on $G$, an additive Haar measure $dY$ on $\mathfrak g$, and an open partial homeomorphism $e$ taking zero to the identity that agrees with matrix exponential on its source. Suppose compact open additive subgroups $L,B$ satisfy

$$
(\operatorname{ad} Y)^{-1}(tB)=tL+\ker(\operatorname{ad} Y)
$$

for every nonzero $t$ in $F$. Here the inverse denotes a preimage and the bracket is $Ym-mY$.

Then $\dim_F\mathfrak g=n+2n^2$. There exist two-sided Haar measures $dg=a\mu$ with $a>0$ and $dh$ on $H$, and a compatible measure $\nu$ on $H\backslash G$. For every compact open $U$ contained in a fixed sufficiently small neighborhood of zero, both $e(U)$ and all its conjugates have $dg$-volume $dY(U)$. For each sequence of nonzero scalars $t_j\to0$ one eventually has

$$
dh(H\cap e(t_jL))=dY(L)\,|t_j|_F^n,
$$

where $|\cdot|_F$ denotes the additive modulus. For this sequence, every distribution representing the orbital integral for $Y$ and $\nu$ satisfies `SquareHomogeneous` of degree $2n^2$ and `OrbitPatch` with that degree, radii $|t_j|_F$ and sets $Y+t_jB$. The latter predicate allows its own compatible measures, so its exact power laws do not require $dY(L)=1$. Existence of the representing distribution is a separate question.
