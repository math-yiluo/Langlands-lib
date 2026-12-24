# Simultaneous transfer from changes of cycles and local charts

This sufficient criterion for Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.4.11(i), pp. 95–96, combines
regular inversion in I.4.9 with the local and Levi arguments of I.4.12,
pp. 96–101. The field is nonarchimedean local of characteristic zero.
Fix a `LocalFamily` in Haar coordinates. The descent and orbital row laws
are obtained from [density of the strong norm locus](NormDensityProof.md)
by `normDensity.laws`.

## Hypotheses

`CyclePatches` uses a chart on a locally compact Hausdorff
zero-dimensional space, coherent source measures, compatible
normalizations and Levi comparisons, the [two sets of cycle
tests](FiniteChanges.md) at each essential point, forward covers and
[reverse patches](ReversePatches.md). `CycleTransfer` requires these
data on the ambient family. It also uses a Levi tower with source and
target charts and source extension over the closures of elliptic images.
For each representative in the tower it requires a family with cycle
patches and the identification of its elliptic rows with the proper
pair coordinates by `LeviRows`. These geometric and analytic inputs
include existence of local changes of complexes and matching root terms.
They are not constructed by the criterion.

`CyclePatches.patches` derives the character rows from the finite tests.
Applying this on the ambient and representative families gives
[`GeometricTransfer`](GeometricTransfer.md). The results on simultaneous
transfer take `LeviSemisimpleDescentStatement` and
`LocalRowComparisonStatement` as further hypotheses.

## Equivalence and constant terms

`nonarchimedean` gives the unique projected transfer with injectivity,
projected range and cuspidal image as in `NonarchimedeanStatement`.
`equiv` identifies the source orbital quotient with the full compatible
family by the geometric transfer construction. Its projection solves the
elliptic row equations. For any other linear equivalence satisfying these
equations, `LocalFamily.unique` identifies its projection. Since every
coordinate is covered, `projectionInjective` identifies the equivalences.
Thus `independent` permits different auxiliary charts and choices of
cycle and lifting data for the same family.

For a proper coordinate $i$ with label $p$, `inverse_levi` recovers $y_i$
by taking the $p$-constant term of the inverse image of $y$ and transferring
in the lower pair. Taking $y$ to be the image of $x$ proves `constant_term`.
In the same way `cuspidal_iff` identifies source cuspidality with vanishing
of all proper coordinates of the image.
