# Principal matching on the two packet orbits

`StarPrincipalTestsStatement` constructs an individual `StarTableDiagrams.Factor` in the setting of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C, Lemma C.3.1 and the twisted comparison of Proposition C.4.1, pp. 170–173. This is a derived criterion using `MixedStableFixedStatement`.

Fix a local system satisfying the component tempered hypothesis up to the ambient degree and `EvenAction` on this range. Choose a table, two tempered keys $x,y$ in the same family within the bound, table labels and operators, and a label $(\rho,d)$. Put $F=\operatorname{jac}(\rho,d)$ and let $k$ count the occurrences of this label at $x$.

`Calculation` supplies a twisted space with endomorphism $J$, twisted vectors $l,m$ and `MixedStable.Tests` for $F,J$. The endpoint conditions `Matches` require each key group in scope and each vector in the prescribed grades. On tests of the same group, the twisted evaluation must agree with the extended character at a principal matching test. It must vanish on the other groups. Assume

$$J^{(k)}l=\varepsilon m,\qquad J^{(k+1)}l=0,$$

where parentheses denote division by the factorial. The scalar is required to be a sign only for $k\le 1$.

The conclusion supplies a factor with those keys, label, scalar and order. Its classical domain is exactly the complex span of all nonnegative iterates of the complex extension of $F$ on the two unsigned packet sums. In particular, ordinary tests for this factor need only be defined on this span. The result leaves the twisted calculation, including the principal tests, as input.
