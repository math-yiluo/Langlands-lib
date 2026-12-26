# The torus sum for the split rank-one parabolic difference

This is a specialization of the invariant calculation in Arthur, *A stable
trace formula III*, §2, pp. 22–24 and Corollary 3.3(a), p. 41, equation
(3.13). Use the single diagonal Levi, central data and Weyl orders of
`SL2ParabolicData`. For a test function $t$ in the two-place space with
local restrictions $J$, write $\phi_t$ for the localized epsilon transform.
The linear map `torusTerms` has coordinates
$$
  a^M(x)\phi_t(x),\qquad x\in\Gamma(M,V,\zeta).
$$
The index runs over the full invariant basis used in the geometric
expansion. The coefficients are those of the orbital range.

## Calculation

Assume the binary splitting and local comparison hypotheses `Binary`
on each admissible pure product at each index $x$. The distinguished
place for the binary splitting may depend on the product and the index.
For fixed $x$, `difference` with `sl2GeometricFactor` identifies the
difference of the weighted values with $\phi_t(x)$ on those products.
The intersection formula for `twoPlaceZero` and linearity extend this
equality to the given test space. The diagonal torus is quasi-split, so
the two coefficients agree. This proves `torusTerms_eq`.

Assume that the invariant and endoscopic weighted summands at $t$ each
have finite support. Their union bounds the support of `torusTerms` by
`finite_torusTerms`. Subtraction inside the finite sum, uniqueness of the
proper standard Levi and the computed Weyl ratio give `sub_par_torus`
$$
  I_{\rm par}^E(t)-I_{\rm par}(t)
    =\tfrac12\sum_x a^M(x)\phi_t(x).
$$

## Evaluation on a representative

For any coefficient family and geometric range, `invariantForm_of_finite`
expands the invariant form at a single test function when the evaluated
summands have finite support. Project that support to the semisimple
parts. In each part, expand the block using the finite support of its
basis coefficients. Outside the projection every term vanishes. The
finite sum over the dependent union of the remaining indices is exactly
the expansion of the form.

Consequently, if a torus test function $g$ has invariant coordinates
$\phi_t(x)$, `sub_par_representative` identifies the difference with
one half of the torus invariant form in the orbital range evaluated at
$g$. Its value is independent of the representative. The construction
of such a representative and verification of the binary laws for given
weighted distributions are separate inputs.
