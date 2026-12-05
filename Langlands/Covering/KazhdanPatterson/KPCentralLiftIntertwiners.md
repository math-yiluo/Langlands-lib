# Scalar operators of genuine intertwiners and central changes of lift

This module provides two tools used in the reduction of Kazhdan–Patterson
Theorem I.2.6 (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed
pp. 67–68) to simple reflections, in the module
`Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction`.

## The map on scalar functions

Write \(S_f\) for the scalar function of a vector \(f\) of a genuine
principal series (`KPPrincipalSeriesCharacter.scalarValue`); it determines
\(f\). `KPPrincipalSeriesIntertwiner.scalarOp J` is the map on functions
on the cover induced by an intertwiner \(J\). It sends \(S_f\) to
\(S_{Jf}\) (`scalarOp_scalarValue`) and every function that is not a
scalar function to \(0\). It forgets the target inducing datum. So it does
not change under `KPPrincipalSeriesIntertwiner.castTarget`
(`scalarOp_castTarget`), and composites of intertwiners whose middle data
are only equal as propositions can be compared through it:

- `scalarOp_comp`: on scalar functions the map of a composite is the
  composite of the maps;
- `scalarOp_smul`: scalar multiples of intertwiners;
- `scalarOp_smul_apply`: the map is homogeneous on all functions. Nonzero
  multiples of non-scalar functions are again non-scalar, so both sides
  vanish there.

`KPPrincipalSeriesCharacter.scalarValue_smul_apply` records that scalar
values are homogeneous in the vector.

## Coefficients

The coefficients \(\zeta\in\mu_n(F)\) of the cover are central
(`inl_mul_comm`, from `CentralTwoCocycle.ker_projection_le_center`).
A lift of the identity permutation matrix is a coefficient
(`eq_inl_of_projection_eq_one`). On a genuine principal series the
coefficient \(\zeta\) acts by \(\varepsilon(\zeta)\)
(`GenuineSmoothRep.coefficient_action`). Hence
\(S_f(x\zeta)=S_f(\zeta x)=\varepsilon(\zeta)S_f(x)\)
(`KPPrincipalSeriesCharacter.scalarValue_mul_inl`,
`KPPrincipalSeriesCharacter.scalarValue_inl_mul`).

The Weyl pullback of an inducing datum along a lift of the identity
permutation is the datum itself. Conjugation by a central element fixes
the covered torus pointwise
(`KPPrincipalSeriesCharacter.weylTwist_eq_self_of_projection_eq_one`;
`KPPrincipalSeriesCharacter.weylTwist_eq_self_of_perm_eq_one` takes a
permutation equal to the identity).

## Lifts of the identity and central changes of lift

`permutationInversions_one_eq_empty`: the identity permutation inverts no
positive root, so its regularizing factor is the empty product \(1\).

- `IsKPRegularizedIntegralFamily.scalarValue_one`: if \(g\) lifts the
  identity permutation, a regularized family for \(g\) with the normalized
  Haar measure acts on scalar values at every parameter by
  \(\varepsilon(\zeta)^{-1}\), where \(g=\zeta\) is the coefficient of
  \(g\). Every parameter lies in the convergence chamber (there are no
  conditions). The normalized measure is the coordinate measure
  (`eq_kpInversionMeasure`, module
  `Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates`). The
  identity permutation has no inversion coordinates, so the product measure
  on the coordinates is the point mass, and the lifted coordinate point is
  the identity (`inversionCoordinates_symm_one`). By
  `integral_kpInversionMeasure` the integral is the value
  \(S_f(g^{-1}x)=\varepsilon(\zeta)^{-1}S_f(x)\).
- `IsKPRegularizedIntegralFamily.scalarValue_mul_inl`: replacing a lift
  \(g\) of \(w\) by \(g\zeta\) multiplies the scalar values of the
  regularized family by \(\varepsilon(\zeta)^{-1}\). In the convergence
  chamber of \(w\) both families are the same regularizing factor times the
  standard integrals. In the inversion coordinates of
  `Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates`, the two
  integrands are \(S_f((g\zeta)^{-1}ax)=\varepsilon(\zeta)^{-1}S_f(g^{-1}ax)\)
  at the same points \(a\). Both sides are finite Laurent functions of the
  parameters, so equality on the chamber gives equality everywhere
  (`IsFiniteLaurentFunction.eq_of_eqOn_open`, module
  `Langlands.Covering.KazhdanPatterson.KPLaurentIntertwinerFamilies`).
