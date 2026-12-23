# The unshifted discrete trace and the height coefficient

`AdelicDiscreteModel` connects the labels in the semi-finite expansion to
Mœglin–Waldspurger, *Stabilisation de la formule des traces (tordue)*,
vol. II, X.5.1, pp. 1204–1206. The distinction between the two evaluations
on p. 1206 matters when using the virtual representations of X.5.8–X.5.9,
pp. 1216–1218.

Use `NormalizedDiscrete.Datum` with the rational origin of the chart
($a=1$), the given adelic automorphism and character. The underlying group
is connected reductive by `InductionData`. The finite family of proper
Levis and regular classes uses `ProperFamily.terms`, with the standard
intertwining operators at zero. `ProperInputs` supplies the hypotheses
for their construction. `label` uses `heckeLabel`, hence the level of
`K.away V`, the double-coset values of $c^V$ with level volume one, and
extension by zero off the away subgroup. Transport along `dimension`
identifies the two smooth models at infinity.

`value` is the weighted trace of `NormalizedDiscrete.piDisc` at frequency
$p$. It uses the adelic Haar measure, the factor
$|\det(1-\theta\mid\mathfrak a_G/\mathfrak a_{\tilde G})|^{-1}$ in the
normalized test and the proper regular-class coefficients in
`Operators.trace`. The factor for the split centre occurs once. The
frequency convention is $\lambda_p(x)=-2\pi i\langle x,p\rangle$.
The labels are selected before twisting by $\lambda_p$.

* `Realizes` requires semi-finiteness, trace class at $p=0$ and the
  identification of each projected trace on the common spectrum with
  `value` at $p=0$ on every adelic test. This is an explicit discrete
  spectral input. It includes the identification with the chosen
  automorphic action. Covariance alone would not determine that action.
* `atHeight` is `NormalizedDiscrete.coefficient`, the integral of `value`
  against $e^{-\lambda_p(X)}\,dp$. At $X=0$ the phase disappears and the
  integral remains. The definition uses the total integral of Lean.
* `IsLift` expresses the test compatibility needed to pass between these
  conventions. On $g$ each shifted trace must factor as the unshifted trace
  on $f$ times a common integrable function of $p$ with integral one.
  This is the spectral condition suggested by spreading a central average
  with a height profile of value one at zero. Existence of such tests and
  the identification in `Realizes` are separate from the definitions.
