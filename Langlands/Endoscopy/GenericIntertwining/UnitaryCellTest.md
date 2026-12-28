# Jacquet tests in a multipliable root chart

This is the counterpart of `SplitCellTest` for the special unitary
group of relative rank one in AGIKMS v3 §§2.6–2.7. It uses the
analytic results `SU21.whittakerStatement` and `SU21.entireSection`.

For the quadratic extension \(E/F\), `UnitaryCell` specifies a
continuous homomorphism, a long representative and a surjective
parametrization of the Jacquet domain by \(E\times E_0\), with \(E_0\)
the line of trace zero. The coordinates carry the product measure
to the Jacquet measure and the character depends only on the first
coordinate. `UnitaryWeight` gives the scalar transformation under
the Borel, including the inverse ratio in the middle entry and the
normalized absolute power. Restriction therefore gives a locally
constant section in `SU21.induced`.

For unitary inducing characters and \(\psi(t)\ne1\), the difference
of the right translate by \(n(t,0)\) and the original section has
compact support on the open cell in root coordinates. Its image
controls the support of the Jacquet integrand in the ambient group.
`UnitaryCell.regular` evaluates this difference on an unramified
line by `JacquetCell.Continues.difference_integral`, changes variables
through the chart and applies Fubini to the integrable difference.
Integrating first in \(E_0\) and dividing by \(\psi(t)-1\) gives the
regularized Whittaker functional of the restricted section.

`UnitaryCell.source` takes an entire lift of that section in the
rank-one model. On \(\Re s>0\) the regularized and ordinary
Whittaker integrals agree by the entire-section theorem. The two
lemmas thus compute the actual continued Jacquet value under the
stated hypotheses, including flat extensions and the common scalar
test on the inducing carrier.
