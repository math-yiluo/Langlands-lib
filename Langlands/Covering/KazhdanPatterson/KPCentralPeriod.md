# Finite quotients from a central period

`CentralPeriodData` records a locally constant group homomorphism to the
integers, written multiplicatively, with compact kernel, together with an
open center and a central element of positive degree. The model is the
determinant order on a finite cover of the multiplicative group of a local
field and a central power of a uniformizer lift. This is an auxiliary
construction for the spectral implication in Li, *La formule des traces pour
les revêtements de groupes réductifs connexes II*, Théorème 5.8.10.

An open normal subgroup containing an element of positive degree `m` has
finite index. Adjoining the kernel of the degree gives a subgroup containing
the kernel of reduction modulo `m`, and the relative index is finite by
openness and compactness of the degree kernel.

Given a test `f` and a point `z`, the degrees of `z⁻¹ x` for `x` in the
support of `f` are bounded in absolute value by some `b`. Take a compact open
subgroup in the degree kernel and the center small enough that `f` is
constant on its translate by `z`. Adjoin the `(b+1)`-st power of the central
period. The resulting subgroup is normal of finite index by the preceding
argument. If `x` in the support has the same image as `z` in this quotient,
the degree bound forces the period exponent to vanish, so `f(x) = f(z)`.
This proves `CentralPeriodData.exists_separating_quotient`.

When the central quotient is compact, `KPTemperedTraceVanishing.eq_zero_of_centralPeriod`
applies `KPTemperedTraceVanishing.eq_zero_of_finiteQuotient` to this quotient
to deduce vanishing at every central point.
