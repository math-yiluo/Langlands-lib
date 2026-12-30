# Bounded derivatives of the defect in a torus chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.8.2, printed pp. 1114–1115, pass from (5) and (6) to a
bound on the strongly regular set just before (7). They apply IX.8.1,
printed pp. 1111–1112. `DefectDerivativeBoundStatement` isolates this
analytic step. In the application, $\varphi_f(X)$ is the endoscopic
invariant weighted integral minus the ordinary one at $\exp(X)\eta$,
with the measures fixed. The statement works for any family of smooth
functions satisfying those estimates and equations.

Choose Euclidean coordinates rescaled so that the open ball of radius two
lies in the chart. `reg` denotes the open strongly regular locus. The
operators $D$ are complex polynomials in the coordinate derivatives,
implemented by `constantCoefficientOperator`. The hypotheses are

* smoothness on the larger open ball intersected with `reg`,
* the identity $\varphi_{zf}=\partial_{hc(z)}\varphi_f$ there,
* a finite family $U_i$ such that every $D$ is a sum of $U_i hc(z_i)$,
* for each $D$, an exponent $N_D$ independent of $f$ bounding
  $|\partial_D\varphi_f|D_R^{N_D}$ on the closed unit ball in `reg`.
  Here $D_R(X)=\prod_{\alpha\in R}|\alpha(X)|$ and the bound may depend
  on $D$ and $f$.

`RegularCut` specifies how to use the real hyperplanes of IX.8.1 when
roots are complex and Weyl fixed subspaces must also be excluded. Off
their union points in the chart must be regular. The absolute product
of the forms must be at most $D_R$ on the closed unit ball. One can
choose a nonzero real or imaginary part of each root and add a real
linear form vanishing on each proper fixed subspace, scaling the added
forms to norm at most one. Repetitions are allowed. This geometric
choice is an input.

For each $D,f$ the conclusion is boundedness of $\partial_D\varphi_f$
on the entire regular locus in the open unit ball. Extending the signed
function across walls and reconstructing a cuspidal test are further
steps of IX.8.2.
