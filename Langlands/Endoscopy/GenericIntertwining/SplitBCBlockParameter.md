# The parameter and central character for split symplectic and odd orthogonal groups

`SplitBCBlockParameterStatement` is a derived input to the scalar calculation in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. It concerns the p-adic case. The archimedean application is separate.

Take the standard Levi of $\mathrm{Sp}_{2n}$ or split $\mathrm{SO}_{2n+1}$ given by cuts $c$. Let $\pi$ be a nonzero irreducible representation of that Levi with `SplitBC.IsTemperedLeviParameter` data. These include the inducing model, standard blocks $X$, general linear parameters for the Artin normalization of a full correspondence and a residual packet occurrence. Take a path beginning at the positive restricted coroots and continuous Weil–Deligne pairs satisfying `ArthurNormalization.BlockPairs` for $X$.

For each additive character and system of `PadicClassical.Constants` over the bottom field, there is a `PadicClassical.Parameter` at the specified lift of $-1$. Its splitting is split and its family of pairs equals the given family. Its torus evaluation $t$ satisfies the general linear occurrence condition `GLBlocks.Occurs` over the original field. For every realization of the standard frame over the bottom field of the common closure, every split central cocharacter $y$ and every vector $v$,

$$\pi(y(-1))v=t(y)v.$$

The occurrence and scalar assertions concern the same torus as the parameter of the returning fibres. This supplies the central action used in the correction for a product of Weyl lifts. Existence of the input correspondence, parameter data and continuous block pairs remains a hypothesis.
