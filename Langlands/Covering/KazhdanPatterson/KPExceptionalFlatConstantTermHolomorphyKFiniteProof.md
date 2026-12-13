# Normalized holomorphy of the compact-finite flat Borel constant term

`kpExceptionalFlatConstantTermHolomorphyKFinite` proves
`KPExceptionalFlatConstantTermHolomorphyKFiniteStatement`. The proof uses the
Weyl sum of Kazhdan and Patterson, *Metaplectic forms*, Proposition II.1.2,
p. 110, and the normalization on p. 114. It adapts the argument in
`KPExceptionalFlatConstantTermHolomorphyReduction` to a single compact-finite
section. This allows both analytic inputs to be applied on the restricted
section space.

## Continuation and normalization

Use `adeleCovolumeHaar K` and fix a section \(f\) in the specified subset.
For each permutation \(w\), apply the intertwining clause of
`kpCoverEisensteinInstance` with the Weyl conjugate of \(\omega\). It gives
\(M_w(\nu,g)=\sum_i a_i(\nu)\psi_i(g)\) with meromorphic coefficients on
a common domain. In `exists_meromorphic_sum_domain`, if the sum has at
least one term, the first coefficient supplies openness and density of the
domain. Multiplication by constants and addition preserve meromorphy there.
If the sum is empty, the function is zero and we use the whole space.
In either case we have a domain \(U_w\) independent of \(g\).

The properties-level proof glues this family to `kpNormalizedIntertwining`
on the convergence chamber \(D_c\). The result \(G_w\) is meromorphic on
\(U_w\cup D_c\). At \(g\) with Iwasawa diagonal \(t\), the original
intertwining integral on \(D_c\) is \(\lVert t\rVert^{w\nu}G_w(\nu,g)\).
Exceptionality gives \(n(l_i-l_j)=j-i\) for \(i<j\), placing zero in the
closed positive chamber. Apply `kpNormalizedIntertwiningHolomorphyKFinite`
to the glued continuation for \(f\). Write \(P=\{(i,j):i<j\}\),
\(N_w=\{(i,j)\in P:w(j)<w(i)\}\) and \(z_{ij}=n(\nu_i-\nu_j)\).
On a neighborhood of zero independent of \(g\), there is a holomorphic
\(h_{w,g}\) for each \(g\) satisfying
\[
 \Big(\prod_{q\in N_w}\Lambda_q(1+z_q)\Big)G_w(\nu,g)
 =\Big(\prod_{q\in N_w}\Lambda_q(z_q)\Big)h_{w,g}(\nu)
\]
on the glued domain where the indicated factors are analytic.

## One neighborhood and the scalar comparison

Use `exists_analyticAt_inv_completedLFunction` and
`exists_analyticAt_inv_one_add` to choose holomorphic germs \(c_q(s)\)
and \(d_q(s)\) representing the reciprocals of \(\Lambda_q(s)\) and
\(\Lambda_q(1+s)\), respectively. The positive exponent \(j-i\) is used
for the shifted factor. Meromorphy and finite order give a punctured
neighborhood where the needed factors are analytic and nonzero. There
are finitely many roots and permutations, so choose one ball \(B\) about
zero satisfying these local conditions and those on \(C\) and the
\(h_{w,g}\). For each \(g\), take
\[
 H(\nu)=\sum_w \lVert t\rVert^{w\nu}h_{w,g}(\nu)
 \prod_{q\in P\setminus N_w} c_q(z_q)
 \prod_{q\in N_w} d_q(z_q).
\]
All factors are holomorphic on \(B\), including the height characters.

Now take any scalar continuation \(\psi\) with domain \(V\). On the
intersection of all glued domains the sum of the height characters times
\(G_w\) is meromorphic. The flat Borel expansion on the nonempty open
chamber and `IsMeromorphicOn.eq_of_eqOn_isOpen` identify it with \(\psi\)
on the overlap with \(V\). At points there in \(B\) with distinct
coordinates, `inv_prod_mul_eq_of_mul_eq` cancels the inversion factors
term by term to give \(C\psi=H\). These points are dense in \(B\cap V\)
by openness and density of the common domain and `dense_setOf_pairwise_ne`.
Continuity gives equality throughout \(B\cap V\). The construction of
\(B\) precedes the choice of \(g\), and that of \(H\) precedes the choice
of \(\psi,V\).
