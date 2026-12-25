# Proof of the full real Levi limit comparison

The theorem `realFullLimit` proves `RealFullLimitStatement` of the module
`Langlands.Stabilization.Local.WeightedReal.RealFullLimit`. It evaluates
the two formulas of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.2(2), p. 186, and II.1.5(1), p. 194, in the
full Levi case of V.1.3, p. 474. The proof uses only the definitions of
the two perturbation sums; it needs no integrability and no existence of
a limit.

First consider the coefficient for the initial Levi at any split space
\(a\). Its spectral limit uses only the roots vanishing on \(a\). Hence
every positive set in \(a\) is empty, and zero is regular for this root
subsystem. The chamber set is the singleton \(\{\varnothing\}\).
By `theta_empty` its denominator is one everywhere. For a family whose
empty chamber value is one, the spectral sum is therefore identically
one and its regular set is the whole dual. Taking the ordinary limit at
zero gives `leviCorrection_initial`.

Now take \(a=\mathfrak a_G\). Every face space is \(a\) because the
additional equations involve a subset of the roots already vanishing
there. A face exists at zero. Thus `only_term` reduces the perturbation
sum to the single `perturbedJ` term for either family, since both take the
empty product at the empty chamber. This gives equality for every height
and hence equality of their `limUnder` expressions.

The full chart fixes the point, so for every real point, singular or not,
its centralizer represents both centralizers in the equisingularity
condition, with identity comparison (`full_equisingular`).
On quotient representatives the weight for the single Levi uses the
initial heights. At zero the exponential equals one. Thus `initial_value`
identifies the densities and discriminant factors in the two integrals on
the same measured quotient.

Finally all restricted roots are zero by orthogonality. Erasing zero
leaves no walls, so `regularApproach` is the neighborhood filter of zero.
Any limit restricts to a limit along the pure filter at zero. Uniqueness
there gives the actual value at zero, and `Filter.Tendsto.limUnder_eq`
identifies the limit expression with that value.
