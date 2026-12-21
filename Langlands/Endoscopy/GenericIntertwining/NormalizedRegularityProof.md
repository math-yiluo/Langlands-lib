# Regularity of normalized Weyl operators on flat families

`Langlands.Endoscopy.GenericIntertwining.normalizedRegularity` proves
`NormalizedRegularityStatement.{u, v, w}`. It transfers regularity from the
same-Levi operator to the normalized Weyl operator, using the decomposition
in `Lift.normalizedOperator` described in the
[statement](NormalizedRegularityStatement.md).

Fix a flat family \(f_s\), an element \(g\) of the group and a complex linear
form \(\ell\) on the representation space. Write \(R_s\) for
`R s D.toLevi x.pullback` and \(N_s\) for
`x.normalizedOperator (π s) (R s) (κ s)`. The local equality `key` holds by
`rfl` because left translation by \(\tilde x\) evaluates a section at
\(\tilde x^{-1}g\). Applying `map_smul` and `smul_eq_mul` then gives
\[
  \ell\bigl((N_s f_s)(g)\bigr)
  = \kappa(s)\,\ell\bigl((R_s f_s)(\tilde x^{-1}g)\bigr).
\]

The translated point is independent of \(s\). Thus `hR` applies to the
original family with its flatness proof `hf`, the point `x.rep⁻¹ * g` and
`ℓ`. It gives analyticity of the second factor at \(s_0\). The hypothesis
`hκ` gives analyticity of the first, so `AnalyticAt.mul` proves the claim.
The argument uses only scalar-valued analytic functions and requires no
topology on the representation space.
