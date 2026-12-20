# The trace form for even special orthogonal groups

`Langlands.Endoscopy.EvenOrthogonal.EvenTraceStatement` expresses the
even orthogonal case of the triangular reduction in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 190–192, in the rational coordinates of `EvenOrthogonal.gram` from
Appendix A.3.

Let $F$ be a characteristic-zero field in `Type`, $d\in F^\times$ and
$m\ge 0$. The quadratic space has $m$ hyperbolic planes and the binary
plane with Gram matrix $\operatorname{diag}(2,-2d)$. Thus the dimension is
$2(m+1)$. With $J$ the full Gram matrix, `lieSpace m d` is the subspace
of matrices satisfying $X^t J+JX=0$ and `lieTrace m d` is the bilinear form
$\beta(X,Y)=\operatorname{tr}(XY)$ on this subspace.

The statement asserts `TraceCartan.Realizes` for `CartanLines.evenSO m d`.
The form is required to be symmetric and left nondegenerate and to admit a
direct sum decomposition with a toral part and two finite-dimensional
subspaces, each orthogonal to itself and to the toral part. The toral block
presentation with $m$ plain coordinates and one trace-zero coordinate gives
\[
  2\sum_i x_i y_i+\operatorname{Tr}_{K/F}(uv),\qquad
  K=F[t]/(t^2-d),\quad u,v\in\ker\operatorname{Tr}_{K/F}.
\]
The predicate allows any presentation with the same line counts. Using the
quadratic algebra uniformly also covers square $d$. Indeed for $u=bt$ and
$v=ct$ the last term is $2dbc$, which by rescaling gives an ordinary split
line when $d$ is a square. The zero-dimensional group is outside this
parametrization.
