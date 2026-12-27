# Interpolation of transfer values in a fibre

Arthur, *A stable trace formula III*, §7, pp. 108–109, uses the relative
transfer factor formula at two auxiliary places to isolate a prescribed
member of the fibre over a strongly regular point. The following
consequence allows any family of distinct characters on the finite group
parametrizing the rational classes.

Use the finite-place component and orbital measure hypotheses of
`LocalOrbitalInterpolationStatement`, including a trivial central subgroup.
Index pairwise nonconjugate strongly regular representatives $x_d$ by
a finite abelian group $D$. For each label $k$ in $K$ take a character
$\chi_k:D\to\mathbb C^\times$ and a row of factors $\Delta(k,d)$.
Assume that the characters are distinct and
$$
\Delta(k,1)\ne0,\qquad
\Delta(k,d)=\chi_k(d)\Delta(k,1).
$$
The Lean characters are multiplicative maps into $\mathbb C$ whose
values are automatically units since $D$ is a group.

`LocalFibreInterpolationStatement` asserts that for any open set $U$
containing the representatives and any family $b_k$, there is a test
$f$ vanishing off $U$ and on every other component such that
$$
\sum_{d\in D}\Delta(k,d) I(x_d,f)=b_k\qquad(k\in K).
$$
Here $I$ denotes `Measures.normalized`. A family supported at one label
isolates its row. The interpretation of $D$ by rational classes in the
stable class, the character parametrization, the relative formula and
the identification of ambient and Levi orbital values are inputs to
the application. This result imposes no instability condition on $f$.
