# Simultaneous transfer from local charts and Levi rows

This is a sufficient criterion for the nonarchimedean assertion in
Moeglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.11(i), pp. 95–96. It combines the filtration of I.4.2 with the
localization and proper Levi arguments of I.4.12, pp. 96–101. The choices
of chart hypotheses and the grading by fixed Lie dimension are derived
for the local family of orbital quotients.

## Inputs

Over a nonarchimedean local field of characteristic zero, fix a `LocalFamily`
and `RowLaws`. `EllipticPatches` asks for a class chart on a locally compact
Hausdorff zero-dimensional space, coherence of the source measures,
compatibility of the family, and character rows covering the essential
source points. The forward covers use regular sections, compact open
patches or descent. The reverse condition is [ReversePatches](ReversePatches.md),
so it asks for data only on the locus in the closure of the essential
stable parameters. `EllipticPatches.data` obtains the forward germs from
the covers and stable local constancy, constructs the top transfers used
in reverse lifting, and supplies the finite inversion blocks.

`GeometricTransfer` asks for these patches on the ambient family, a Levi
tower satisfying the source and target chart conditions, and local source
extension over the closures of the elliptic images as in
[TowerCriterion](TowerCriterion.md). Each representative Levi needs a
family with elliptic patches and [LeviRows](LeviRows.md) identifying its
elliptic list with the ambient pairs over that representative. The final
comparison uses `LocalRowComparisonStatement`, and the grading also uses
`LeviSemisimpleDescentStatement`. The result is conditional on these inputs.

## Assembly and consequences

Every proper pair label is represented. `lower` uses the Levi family above
that label to construct matching tests. The permutation and comparison
formulas on rows give the Levi action. Applying `properPieces` to the
resulting Levi data proves detection and lifting on the proper pieces.
The source charts give incidence and extend the source patches to all
parameters. This proves the source grading. Incidence on the stable side
gives the leading term condition. The row comparison yields a common
extension to all pair coordinates. Finally `nonarchimedeanReduction` uses
these results with inversion and the local comparison on the ambient chart.

Thus `nonarchimedean` gives unique transfer, injectivity, the full projected
simultaneous image and equality of the cuspidal images. `equiv` identifies
source classes with all compatible extended families, and `project` gives
the prescribed elliptic transfer. `inverse_levi` recovers each proper pair
value by transferring the corresponding constant term of the reconstructed
source. `below_iff` identifies vanishing of all components of degree at
least a given bound with vanishing of the corresponding source constant
terms for all source Levis of at least that degree. Taking the bound zero, `inverse_cuspidal`
characterizes cuspidality by vanishing on every proper pair.
