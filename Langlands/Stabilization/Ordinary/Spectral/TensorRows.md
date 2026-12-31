# Identifying individual finite character rows on a height quotient

This is an auxiliary calculation for the finite unitary part of Arthur,
*A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89, (6.6).
An outer operator can vanish in one representation while acting
nontrivially in another. To keep both contributions separate, `tensorRow`
forms the linear combination of the density tensors attached to every
class in a finitely supported row. `scalarRow` evaluates this tensor
against the middle kernel moments at a given height.

`integrable_tensor` pulls the compactly supported density integrand back
along the measure-preserving product parametrization. Fubini gives an
integrable inner integral. The product expansion of the ordinary density
and uniqueness of its tensor identify this inner integral pointwise.
`scalar_integral` sums the resulting integrable functions over the row
support. Its integral equals the same linear combination of ordinary
traces on the pair of tests.

For `coefficients_ext`, take two rows agreeing on these tests. Their
difference annihilates the span. Interpolation on its finite support
with point indicators kills every coefficient. `identify_branch` applies
this result after pulling back a dominated inducing density to the height
quotient. It identifies the entire compound row provided the scalar row
agrees almost everywhere with this density for each pair. That matching,
the realized kernel family with local outer separation and the measured
parametrization are hypotheses.
