# The number-field Hasse kernel for trialitarian groups of type D₄

`Langlands.GroupScheme.numberFieldTrialitarianTypeDHasse` proves
`Langlands.GroupScheme.NumberFieldTrialitarianTypeDHasseStatement.{u}`.
The group is affine, locally of finite type, simply connected and absolutely
almost-simple over a number field. Its actual Tits index has Cartan matrix
`CartanMatrix.D 4`, with each leaf moved by some element of the full star
action. This covers both the cyclic and symmetric actions on the three leaves.
A cocycle on a finite Galois field cover that is trivial on the full pullback
at every place is a coboundary on the original cover.

The theorem applies `numberFieldTrialitarianTypeDHasse_of_quadratic_reduction`
to `totallyComplexQuasiSplitTrialitarianCocycleVanishing`. The reduction uses
vanishing first to obtain a totally imaginary quadratic quasi-splitting
field disjoint from the star field. Triality persists over this quadratic
extension. Applying vanishing to a finite Galois field refinement of the
pulled-back cover gives triviality on the full pullback.

The quadratic kernel theorem passes to a locally trivial cocycle on the
quadratic cover. It lifts that representative to the torus given by the
intersection of a Borel and its opposite quadratic conjugate, retaining
triviality at the real places. The torus projections correspond to the
central rank-one group and the Weil restriction of a rank-one group from a
cubic leaf field. The proof trivializes the leaf component first and
descends the conjugated central group and its torus. Rank-one Hasse
triviality from reduced-norm locality then trivializes the remaining
component.

The quadratic quasi-splitting step is Lemma 6.29 of Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), printed pp. 373–374. The relative
quadratic argument follows their proof of Theorem 6.6 in §6.8, printed
pp. 374–375, using the opposite-Borel lift of Lemma 6.28, printed pp. 369–370.
