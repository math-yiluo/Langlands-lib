# Polynomial one-parameter subgroups of invertible matrices

`PolyCurve u` says that $u:\mathbb C\to\mathrm{GL}_m(\mathbb C)$ is additive,
$u(r+s)=u(r)u(s)$, and has polynomial entries. For such a curve:

- `zero`: $u(0)=1$.
- `mat` is the matrix of entry polynomials, with `mat_eval` and `mat_eval_apply` recovering
  $u(r)$ by evaluation. `matInv` is `mat` evaluated at $-X$. `mat_mul_matInv` and
  `matInv_mul_mat` hold because $u(r)u(-r)=1$, so `toGL` is an invertible matrix over
  $\mathbb C[X]$ with `toGL_map`: evaluation at $r$ gives $u(r)$.
- `velocity` is the coefficient of $X$, that is $u'(0)$.
- `velocity_ne_zero`: an injective curve has nonzero velocity. The Taylor expansion at $r$
  gives $u'(r)=u'(0)u(r)$ from additivity, so a zero velocity makes every entry polynomial
  constant and $u$ constant.
- `velocity_scale`: if the $(i,k)$ entry satisfies $\lambda\,u(r)_{ik}=u(\mu r)_{ik}$ for all
  $r$, then $\lambda\,u'(0)_{ik}=\mu\,u'(0)_{ik}$, by comparing coefficients of $X$
  (`coeff_one_comp_C_mul_X`).
