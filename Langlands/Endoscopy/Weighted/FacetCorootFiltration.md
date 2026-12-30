# Triangularity of the coroot displacement

This module derives the filtered identity needed for the comparison of
Haar volumes. Write $K=F^{\mathrm{sep}}$. Homogeneous coordinates of
positive degrees $d_j$ give a rational unipotent point $b(x)$ for each
$x\in F^n$ and an $F$-linear isomorphism $\ell$ from $F^n$ to the Lie
radical $\mathfrak u$. Put
\[
 W_i=\{z\in F^n\mid z_j=0\text{ if }d_j\le i\},\qquad
 S_i=\ell(W_i).
\]
`stepSpace` regards $S_i$ as a subspace of the ambient rational Lie
algebra. Denote the span of a rational subspace $S$ over $K$ by $S_K$.

## Extension of scalars and projections

`contract` uses the scalar extension isomorphism for Lie kernels. A linear
functional $p\colon K\to F$ induces the map $c\otimes X\mapsto p(c)X$.
Choosing $p(1)=1$ gives a retraction to the rational space. In particular,
the extension of a rational vector belongs to $S_K$ exactly when the
original vector belongs to $S$ (`spread_iff`).

If a rational subspace is stable under brackets with the rational Levi
algebra, its span over $K$ is stable under brackets with every toral
vector by `toral_spread` and bilinearity. Such a span is closed under
all chart projections (`part_mem`). To isolate component $a$, eliminate
each $b\ne a$ successively by applying
\[
 \frac{\operatorname{ad}(H)-\lambda_b(H)\,\mathrm{id}}
      {\lambda_a(H)-\lambda_b(H)}.
\]
`separate` supplies a coroot tangent $H$ with nonzero denominator. Each
operator fixes component $a$, kills component $b$, and preserves all
zeros already obtained. This works also for the toral label.

The radical is stable under the Levi algebra by the bracket rule for
cocharacter weights. Its geometric span has only strictly positive
components by `InApartment.weight_support`. Each $S_i$ is stable by
`unipotentLieEquiv_symm_ad_eq_zero` from `UnipotentRationalDisplacement`.

## First difference on a filtration step

Write $T_x=\operatorname{Ad}(b(x)^{-1})$ and $D_x H=T_x H-H$.
For a rational Levi vector $H$, `smul_sub_mem_radical` and
`commVector_add` give $D_xH\in\mathfrak u$ and, for $z\in W_i$,
\[
 D_{x+z}H-D_xH-[H,\ell z]\in S_{i+1}.
\]
The Lie kernel map preserves brackets and intertwines the adjoint
actions. Induction on a linear combination of rational Levi vectors
therefore gives these inclusions over $K$ for all geometric toral $H$.

Apply the $a$-projection to the difference for $H_a$. Its bracket term
is $2\pi_a\ell z$. Dividing by two and summing over the roots recovers
$\ell z$, since the toral component of a radical vector vanishes.
For $B(g)$ defined in `FacetCorootAction`, `vector_mem` and `vector_step`
thus give
\[
 B(b(x)^{-1})\in\mathfrak u_K,\qquad
 B(b(x+z)^{-1})-B(b(x)^{-1})-\ell z\in (S_{i+1})_K.
\]
All rational vectors in the last display are viewed after extension to $K$.
