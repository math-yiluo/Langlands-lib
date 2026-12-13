# Removing a determinant twist from a lift

Suppose $n$ is nonzero in the local field $F$, and $\chi$ is a smooth character of
$F^\times$ trivial on $\mu_n(F)$. Let $\tau$ be equivalent to
$\pi\otimes(\chi\circ\det)$. Suppose $L$ is a genuine smooth representation satisfying
`IsKPCharacterLift` with $\tau$, essentially square-integrable modulo the centre for
every Haar measure on the quotient. Suppose also that the section at the scalar $a^n$
acts by $\chi(a^r)\omega(a)$ on $L$. `KPUntwistLiftStatement` asserts that $\pi$ has a
lift with the same integrability property and scalar power actions $\omega(a)$.

This is an internal consequence of the character identity in `KPCharacterLift`.
It allows the linear model to vary by an unramified determinant twist, as occurs in
`GeneralLinearDiscreteSeriesGlobalizationStatement`.

* `exists_smooth_root_of_trivial_on_roots` first defines $a^n\mapsto\chi(a)$ on
  the subgroup of powers by factoring through the kernel of the power map.
  `CommutatorTwistModel.exists_extend_character` extends this to a character $\eta$
  of $F^\times$. Its kernel contains the image of the open kernel of $\chi$ under
  the power map, a neighbourhood of one by `localFieldPowerMapOpenAtOne_units`.
* `IsKPCharacterLift.twist_determinant` twists the two representations by $\eta$
  on the projected determinant and $\chi$ on the linear determinant. By
  `JacquetLanglands.HasCharacterValue.twist`, the multiplier at the twisted star of $x$
  is $\eta(\det(x^n))$. This equals $\chi(\det t)$ whenever $t^n=x^n$, so it factors
  out of the entire sum.
* `kpUntwistLift` uses `IsKPCharacterLift.of_linear_equiv` to transport character
  values, then applies the twist formula with the inverse characters. On a scalar
  power lift the projected determinant is $(a^r)^n$, cancelling the factor
  $\chi(a^r)$. The cover twist preserves essential square-integrability by
  `essentiallySquareIntegrableModuloCenter_twist`.
