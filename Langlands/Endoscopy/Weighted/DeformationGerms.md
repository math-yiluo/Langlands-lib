# Ordinary unit germs from the two deformations

`DeformationGermsStatement` expresses the sufficient conditions of
`UnitRealization` using families of `twistedUnitIntegral` values on the
original center and on the centers of the inducing Levis. It refers to
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196, II.1.7, pp. 199–203, and II.4.7,
pp. 307–308. The analytic input to `UnitDeformation` uses the method of
Arthur, *The local behaviour of weighted orbital integrals*, §6,
pp. 250–254. The statement here is conditional and the module gives no
proof.

For an orbital generator $\gamma$ and ambient Levi $H$,
`WeightedDescent.OriginalOrbits` enumerates the intermediate integrals
by the terms of the diagram together with the initial term, with
coefficient one. The values are those of the original and induced forms
on the shifts of $\gamma$ and their inductions. The entire family must
belong to the complex span of `unitTerms` for the specified coefficients.
The unshifted value must equal the `limUnder` of the deformation of
II.1.5 in general position. This is the defining prescription for the
singular value. The hypothesis does not assert convergence or an error
estimate.

`FlatData.InducedOrbits` retains the equisingular orbit rows, restricted
bases, character avoidance data and slices of `FlatData.OrbitCharts`.
For each generator $\eta_i$ in the induction to $L$, it uses the finite
interval $L\le R\le H$ on the second center. The family consists of the
values of the $R$-forms on the shifts of $\eta_i$ induced to $R$. It must
lie in the span of `unitTerms` with coefficients given by the chosen
basis sums on that center. The value on $\eta_i$ must again be the
`limUnder` of this sum in general position. The second center has its
own separating set of characters, as required by `InducedFamily`.

`FlatData.UnitOrbits` imposes both conditions throughout the diagram and
requires shifts of the generators to remain in the geometric span.
Under separation of constants on the first center, the conclusion gives
the original compact values and all the induced orbit charts. Indeed,
apply `UnitSumStatement` twice, splitting off the initial term on the
first center and rewriting the sum over the subtype as a filtered sum on
the second. Then `UnitGermsStatement` gives the ordinary descent and
estimate in `Realizes` and the logarithmic expansion on the span with
constant equal to the unshifted value. The two-center argument for these
unit forms uses the stated orbit and slice hypotheses throughout.
