# Recognizing rows with the quasi-split group

The exponential pullback in AGIKMS Appendix D.3–D.4 must retain the endoscopic rows even when the sum on the inner form is empty. `QuasiSplitRowsStatement` gives a criterion using the quasi-split group $S$ in the ordinary context $C$.

`ChartRows.QuasiSplitRow C h` requires that $h\in H(F)$ be strongly regular and that there be a strongly regular $s\in S(F)$ for which $h$ is an image in the sense of Langlands–Shelstad §1.3, using the identity twist of $S$. The centralizer conditions are geometric. No match in $G(F)$ occurs in this definition.

Let $F$ be a nonarchimedean local field of characteristic zero, with algebraic closure $K$. The groups $G,S,H$ are affine and locally of finite type and $S,H$ are connected reductive. Suppose $h$ is an exponential of $y\in\operatorname{Lie}H(F)$. Then `QuasiSplitRow C h` is equivalent to the existence of $z\in\operatorname{Lie}S(F)$ and a Lie image diagram `C.ImageAt y z`. Either condition implies $y\in C.\mathrm{Rows}$, the row locus defined by the nonvanishing of the ambient roots in pinned coordinates. Only this implication to the row locus is asserted.
