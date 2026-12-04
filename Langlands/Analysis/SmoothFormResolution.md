# Invariant smooth forms on a convex open set compute group cohomology

Let a group \(\Gamma\) act on an open set \(U\) of a finite-dimensional real normed space \(E\)
through maps \(\varphi_g\) that are smooth on \(U\), and let \(\tau\) be a complex
representation of \(\Gamma\) on a finite-dimensional normed space \(F\). This file proves that
the group cohomology of \(\tau\) is the cohomology of the complex of \(\Gamma\)-invariant
smooth \(F\)-valued forms on \(U\), when \(U\) is convex, contains \(0\), and the action admits
smooth orbit cutoffs (`SmoothOrbitCutoff`). This is Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.2.2,
printed pp. 139–140, for a convex open set in place of the symmetric space. The cutoffs
replace the averaging over finite isotropy groups in the general case of that proof, so
torsion in \(\Gamma\) is allowed.

## Forms and the twisted action

Forms are functions \(E\to E[\bigwedge^q]\to_L F\) that are smooth on \(U\) and vanish
outside \(U\) (`smoothSections`). `formAction` is the action of Borel–Wallach VII.1.5,
printed p. 139,
\[(g\cdot\alpha)(x)=\tau(g)\circ\alpha(\varphi_{g^{-1}}x)\circ D\varphi_{g^{-1}}(x)\]
on \(U\), extended by zero. It uses the pullback `formPullback` and the coefficient map
`coefficientCLM`. Pullbacks of smooth forms along smooth maps are smooth
(`contDiffOn_formPullback`). Smoothness of a family of alternating maps is tested on its
evaluations (`contDiffOn_continuousAlternatingMap_of_apply`). The chain rule for the action
(`fderiv_action_mul`, `fderiv_action_one`) makes this a representation `formRep`.

`formDerivative` is the exterior derivative on \(U\), extended by zero. It commutes with the
action (`extDeriv_formAction`) by Mathlib's `extDeriv_pullback` together with
`extDeriv_compContinuousAlternatingMap`, which moves a fixed linear map of coefficients
through the exterior derivative. `closedForms` and `closedFormRep` are the closed forms and
their representation. `closedFormInclusion` and `formDerivativeHom` are the inclusion of
closed forms and the exterior derivative into closed forms of one degree higher, as
morphisms of representations.

## The resolution

For each \(q\) the sequence
\(0\to Z^q\to\Omega^q\xrightarrow{d}Z^{q+1}\to0\) of closed forms, forms and closed forms is
short exact (`formResolution_shortExact`). Exactness in the middle holds by definition.
Surjectivity of \(d\) (`formDerivativeHom_surjective`) is the Poincaré lemma on the convex
set, `exists_primitive_of_convex` from `Langlands.Analysis.ConvexPoincare`. The form
representations have vanishing positive-degree group cohomology
(`groupCohomology_isZero_formRep`) by `groupCohomology_isZero_succ_smoothSections` from
`Langlands.Analysis.SmoothSectionAcyclicity`, since the action on forms is transport along
the base followed by a linear map of fibers.

In degree zero a smooth function with vanishing derivative on a convex set is constant
(`eq_of_extDeriv_eq_zero`). Hence constant forms (`constForm`) identify \(F\) with the closed
\(0\)-forms (`closedFormsZeroEquiv`), and \(\tau\) with `closedFormRep` in degree zero
(`constFormIso`).

`nonempty_groupCohomologyEquivInvariantForms` combines these with
`nonempty_groupCohomologyEquivInvariantResolution` from
`Langlands.Representation.Homological.GroupCohomologyDimensionShift`. In degree \(q+1\) the
group cohomology of \(\tau\) is isomorphic to the invariant closed \((q+1)\)-forms modulo the
exterior derivatives of invariant \(q\)-forms.
`nonempty_groupCohomologyZeroEquivInvariantForms` identifies degree-zero cohomology with the
invariant closed \(0\)-forms.

The retained source is `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
