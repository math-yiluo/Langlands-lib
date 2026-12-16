# Recovering the Harris sheaf determinant from the Lie action

`KottwitzPointCount.determinantCondition_of_fieldLieActionP_det` proves
`FieldLieActionPDetConverseStatement`. Together with `fieldLieActionP_det`
this identifies the full sheaf condition over an infinite field with the
determinant identity on the field Lie space for every linear combination
of the given order basis. The proof starts with the abelian scheme and the
prime-local action alone.

## Evaluation on a global chart

`eval_map_liePSectionDeterminant` works over any field $k$ and for any finite
family in a ring acting through prime-local endomorphisms. Choose the basis of
global Lie sections given by the chart and use `liePSectionDeterminant_eq_basis`.
The global functions isomorphism $\sigma\colon\Gamma(\operatorname{Spec} k,
\mathcal O)\simeq k$ transports this basis to `FieldLie k B` by
`Module.Basis.mapCoeffs`. Indeed, $\sigma(c)$ acts there by $c$ since field
scalars act through $\sigma^{-1}$. The basis vectors are unchanged. The two
actions have the same underlying function, so their matrix entries correspond
under $\sigma$. As in `HarrisKottwitzFieldLie`, this lets us apply
`HodgeDeterminant.map_polynomial_of_toMatrix`. Evaluating the transported
polynomial using `HodgeDeterminant.eval_polynomial` gives the determinant of
the field-linear combination.

## All charts and smaller opens

Take any finite free Lie chart on $U$ and any open $W\subseteq U$. Since
$\operatorname{Spec} k$ has one point, there are two cases.

* On the empty open all coefficients are equal because the ring of sections
  is trivial.
* If $W$ is the full open, then so is $U$, with the identity inclusion.
  By naturality of `Scheme.ΓSpecIso`, the structural map on sections followed
  by $\sigma$ is $f$. Mapping coefficients by $\sigma$ is injective, so it
  suffices to compare the two resulting polynomials over $k$. Here infinitude
  of $k$ allows `MvPolynomial.funext`. At every assignment the global chart
  calculation and the assumed determinant identity give the same value.
