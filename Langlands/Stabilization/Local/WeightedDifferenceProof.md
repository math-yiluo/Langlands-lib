# Proof of the weighted difference formula

The module proves `LinkPair.WeightedDifferenceStatement` by the subtractions
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.3(2) and VIII.4.4(4), pp. 973–977, with the sign explained in
`WeightedDifference`.

## The defect formula

`defectFormula` inserts the intermediate sum
$T=\sum_L I_M^L(\gamma,{}^c\theta_L^{G,\mathcal E}(f))$ of the ordinary
weighted forms on the endoscopic theta values. By `LinkPair.proper` the
weighted forms agree on every proper Levi, so the endoscopic compact integral
minus $T$ keeps only its top term; since `θE ⊤` is the inclusion of compact
classes (`LinkPair.diagE`), that term is the geometric defect `defect γ f`.
By `LinkPair.above` the theta maps agree above the bottom, so the ordinary
compact integral minus $T$ keeps only its bottom term, `I ⊥ γ (difference f)`.
Subtracting the two identities eliminates $T$. The argument does not need
`⊥ ≠ ⊤`: when the interval is a single point both identities still hold.

With the stabilization hypothesis `Stabilized` the defect is zero
(`stabilized_zero`), and the defect formula rearranges to `compactIdentity`.

## Support and compactness

`atInfinity` takes the union of the two compact sets given by
`Support.ordinary` and `Support.endoscopic` for the input `f`. A support
disjoint from the saturation of the union is disjoint from both individual
saturations, so both compact terms vanish in the defect formula.

Under `Stabilized`, `compactDifference` proceeds as follows. The height on
the bottom chart is locally constant, so its image of the compact set from
`atInfinity` is finite (the private lemma `heights`). By `Support.invariant`
the saturation of that set has the same heights. A distribution supported at
any other height therefore has support disjoint from the saturation, and it
vanishes on `difference f` because the defect is zero. By `Support.detects`
every orbital value of `difference f` at such a height vanishes. The second
part of `OrbitalChart.CompactClassStatement`, applied with the finite set of
heights, places `difference f` in the image of the compact classes.

`weightedDifference` assembles these results.
