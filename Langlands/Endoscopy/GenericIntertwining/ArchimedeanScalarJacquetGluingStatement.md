# Reconstructing Whittaker families from scalar Jacquet continuations

`ScalarJacquetGluing` isolates a sufficient condition for the continuation assertion of Wallach, *Real Reductive Groups II*, Theorem 15.4.1, p. 381, as formulated in `CuspidalJacquetContinuation`. This is a derived reduction. The hypotheses on the inducing representation are unitarity and the existence of the given smooth Whittaker form. The reduction also assumes absolute convergence on a common translated positive cone. In particular it can be applied with discrete series inducing data.

Write $C_r$ for `P.positiveConeTranslate r`. For a smooth section $F$ at exponent zero let $F_x$ be its flat transport to exponent $x$. Keep the same `GenericCell B P c χ` and `SmoothWhittaker c χ σ ω` as in the continuation assertion. The extra hypothesis is that for every $F$ and real $r$ there exists a scalar function $J$ on the complex parameter space such that

- $J$ is analytic along each complex affine line on the inverse image of $C_r$.
- For some real $s$, on $C_s$ one has
  $$J(x)=\int \omega(F_x(n^{-1}k))\chi(n)^{-1}\,d\mu(n),$$
  with $k=\texttt{c.long}$ and the measure of the cell $c$.

Both $J$ and $s$ can depend on $F$ and $r$. The conclusion is the existence of a family satisfying `EntireJacquet`, including the character law at each exponent and agreement on one common cone for all sections. This module states the implication. The scalar extension hypothesis itself is a separate analytic problem.

The rationale is that translates of the positive cone are convex, cover the parameter space, and have arbitrarily deep common subcones. The one-variable identity theorem along lines should therefore glue the scalar extensions and propagate linearity. The propagation of continuity in `ArchimedeanContinuation` and the translated sections of `ArchimedeanModerateAction` allow the same argument for the character law, even though translation of a flat section need not be flat.
