# Rotating a sign representative to fix a split coroot

Let $F$ be a relative family of strongly orthogonal real roots $\alpha_j$
on a theta-stable Cartan $\mathfrak h$. Write $D_j$ for the compact direction
of the corresponding real triple and $H_j$ for its split coroot.
`IsRelativeTransformedCartan` specifies a theta-stable Cartan spanned by the
common kernel of the $\operatorname{Re}\alpha_j$ in $\mathfrak h$ and the
$D_j$. Its existence follows from `exists_iteratedInverseCayleyCartan`.
The common kernel can contain split directions.

Suppose $g$ fixes this kernel pointwise and acts on each $D_j$ by the sign
$(-1)^{s_j}$. Then `RealizesSigns.exists_rotation` gives, for each index $i$,
a real $x$ such that
$$
\operatorname{Ad}(g\exp(xD_i))H_i=H_i.
$$
This extends the phase calculation in `CayleyLeviRotation` to the full
ambient group and several transformed roots. No connectedness assumption is
needed.

The sign action preserves the transformed Cartan by its spanning formula.
On a vector $Z+\sum_j r_jD_j$ with $Z$ in the common kernel, the transformed
root $\beta_i$ has value $2r_i\mathrm i$ by `iteratedInverseCayleyRoot_apply`.
Consequently conjugation carries $\beta_i$ to $(-1)^{s_i}\beta_i$.
Strong orthogonality supplies the commuting triples used in that formula
and implies the off-diagonal root and coroot pairings vanish.

Put $V_i=E_i+E_i^\dagger$ for the positive vector $E_i$ of the triple.
The bracket equations of `iteratedInverseCayleyRoot_isNoncompact` applied
to $H_i/2,V_i/2$ give root vectors $H_i\pm\mathrm i V_i$ of weights
$\pm\beta_i$ by `rootPlane_mem_cartanRootSpace`. The complex adjoint of
$g$ therefore takes the first root vector to $c$ times one of these two,
with $c\ne 0$, since the root spaces have complex dimension one.
Choosing $x=-\arg(c)/2$ changes the coefficient to $|c|$. Taking the real
part shows the adjusted action takes $H_i$ to $|c|H_i$. The invariant
trace form is positive on the nonzero split coroot, so $|c|=1$.
