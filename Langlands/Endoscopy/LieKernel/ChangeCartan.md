# Cartan subspaces and discriminants under an automorphism commuting with brackets

The module `Langlands.Endoscopy.LieKernel.ChangeCartan` proves the pointwise
assertions of `KernelChangeStatement` (module `Langlands.Endoscopy.LieKernel.Change`)
that concern a single regular element and do not involve measures. Throughout,
$\tau$ is a linear automorphism of a Lie algebra $L$ over $F$ with
$\tau[y,x]=[y,\tau x]$ for all $y,x$. For the rational Lie algebra of a connected
reductive group over a nonarchimedean local field this hypothesis follows from
commutation with the rational adjoint action (`ChangeCartan.map_lie`, a wrapper of
`ChangeAdjoint.map_lie` with `ChangeAdjoint.reduced_dense`).

Write $\mathfrak t_x=\ker\operatorname{ad}x$ (`Cartan G x` in the group case) and
$D(x)=\det(\operatorname{ad}x\mid L/\mathfrak t_x)$ (`lieDiscriminant`), and
$|\cdot|_F$ for `LocalField.residueNormalizedAbsoluteValue F`.

## Linear algebra

- `ChangeCartan.ad_map`: $\operatorname{ad}(\tau x)=\tau\circ\operatorname{ad}x$,
  since $[\tau x,y]=-[y,\tau x]=-\tau[y,x]=\tau[x,y]$.
- `ChangeCartan.ker_ad_map`: $\mathfrak t_{\tau x}=\mathfrak t_x$, because $\tau$ is
  injective. `le_comap_ker` and `map_ker` show $\tau\mathfrak t_x=\mathfrak t_x$, and
  `ChangeCartan.restrictEquiv` is the restriction $\tau|_{\mathfrak t_x}$ as a linear
  automorphism of $\mathfrak t_x$ (`restrictEquiv_apply` is definitional).
- `ChangeCartan.lieDiscriminant_map`: with $\bar\tau_x$ the map induced by $\tau$ on
  $L/\mathfrak t_x$,
  $$
  D(\tau x)=\det\bar\tau_x\cdot D(x),
  $$
  since $\operatorname{ad}(\tau x)$ induces $\bar\tau_x\circ\overline{\operatorname{ad}x}$
  on $L/\mathfrak t_{\tau x}=L/\mathfrak t_x$ (`det_mapQ_congr`,
  `Submodule.mapQ_comp`).
- `ChangeCartan.det_eq_mul`: for $L$ finite-dimensional,
  $\det\tau=\det(\tau|_{\mathfrak t_x})\det\bar\tau_x$
  (`LinearMap.det_eq_det_mul_det`); hence $\det\bar\tau_x\ne0$ (`det_mapQ_ne_zero`).

## The factor identity

`ChangeCartan.lieDiscriminantFactor_map` takes square roots of absolute values in
`lieDiscriminant_map`. With $\delta(x)=|D(x)|_F^{1/2}$ (`lieDiscriminantFactor`)
and `det_eq_mul`, `ChangeCartan.factor_identity` gives
$$
|\det(\tau|_{\mathfrak t_x})|_F^{1/2}\,\delta(\tau x)=|\det\tau|_F^{1/2}\,\delta(x).
$$
`ChangeCartan.sqrt_det_pos` records that the square root of the absolute
determinant of an automorphism is positive.

## Regular elements of a reductive group

Let $G$ be connected reductive over a nonarchimedean local field and let $\tau$
commute with the rational adjoint action.

- `ChangeCartan.cartan_map`: `Cartan G (τ x) = Cartan G x`, by `ker_ad_map`.
- `ChangeCartan.torus_map`: `torus G (τ x) = torus G x`. The rational stabilizers
  agree since $g\tau x=\tau x\iff\tau(gx)=\tau x\iff gx=x$; this needs only the
  equivariance and injectivity of $\tau$.
- `ChangeCartan.regular_map`: if `Regular G x` then `Regular G (τ x)`. The
  discriminant condition follows from `lieDiscriminant_map` and
  `det_mapQ_ne_zero`; the condition on the scheme-theoretic centralizer is
  unchanged because $Z_G(\tau x)=Z_G(x)$ (`ChangeAdjoint.elementCentralizer_map`).
