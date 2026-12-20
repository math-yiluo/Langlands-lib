# Comparing Aubert operators through a rational chart

Let $F$ be a nonarchimedean local field and $G$ a locally compact nonarchimedean group. Fix `D : RationalRealization F G`. Its chart gives a connected reductive group over $F$, its rational point group $X$, a maximal split torus and a generic cocharacter. Write $e:X\to G$ for the topological group isomorphism. The two groups and $F$ lie in `Type u`. The smooth complex representations have spaces in `Type (max (u+1) v)`.

Write $K_0$ for the exact Grothendieck group of finite-length smooth complex representations. For each subset $J$ of the simple roots, transport the standard parabolic, Levi and unipotent radical from $X$ to $G$ along $e$. On either group $H$, let
$$
 A_H=\sum_J(-1)^{|J|}\,i_J^H r_J^H
$$
on $K_0(H)$, using normalized Jacquet restriction followed by normalized parabolic induction. In Lean, $A_G$ is `D.concreteOp`, $A_X$ is `D.op`, and pullback $e^*$ is `D.classMap`.

`RationalOperatorStatement` asserts the equality of linear maps
$$
 e^* A_G = A_X e^* .
$$
It also gives a criterion for `D.IsAubertDual π σ`. For smooth representations $\pi,\sigma$ of $G$, the predicate holds exactly when both have finite length and there is a simple-root subset $I$ with `D.InSeries I π` such that
$$
 A_G[\pi]=(-1)^{|I|}[\sigma].
$$
Here the series condition concerns $e^*\pi$ on $X$. It requires irreducibility and occurrence as a subquotient of normalized induction from an irreducible cuspidal representation of the standard Levi indexed by $I$. The predicate uses the same support and sign in the equation $A_X e^*[\pi]=(-1)^{|I|}e^*[\sigma]$.

This is a naturality statement derived from `GroupTransport.alternatingOperator_transport` and the standard parabolic comparisons in `RationalTransport`. The sign convention corresponds to Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix B.1–B.2, especially Theorem B.2.3(2). The statement compares class criteria given the chart. It does not assert existence of a chart or construct an Aubert dual.
