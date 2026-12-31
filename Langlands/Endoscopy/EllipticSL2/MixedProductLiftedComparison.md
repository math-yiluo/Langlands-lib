# Genuine and auxiliary decompositions for mixed products

In `RealSheets.ProductRows.Arithmetic.Mixed`, `compared hρ Q` pushes each
finite sum in the family `Q` through `compareTarget`. It changes the real
genuine tests to auxiliary tests using the smooth characters `ρ` and keeps
the finite torus tests fixed. By `down_compareTarget` and functoriality of
`Finsupp.mapDomain`, `down_compared` gives exactly the original family of
ordinary tests after descent.

Take finitely many real places of a number field and a finite set `S` of
finite places. The quadratic parameter is nonsquare at each selected place.
Choose lifts `C` and `C'` in the genuine and auxiliary presentations. Each
regular real lift projects to its sample, and each singular lift over label
`k` projects to the central tuple `z (π k)`. The singular lifts can vary with
the tuple of finite points. The two families may choose independent sheets
at finite places and independent compatible quotient measures `O`, `O'`
for the same finite normalizations `N`.

The real data include the parameters `a,t`, non-norms `u`, group Haar
measures `μ`, torus measures `dt`, and quotient measures `ν` satisfying
`CompatibleOrbits` for every regular orbit pair. The auxiliary row also
uses `s`, characters `χ` restricting to the norm sign on scalars, and
torus characters `θ` satisfying
`rootParameter (χ i) x * θ i (hilbertMap _ x) = 1` at every coordinate.

* `Lifts.genuineFormula` applies `root_eq` at the chosen lifts.
  `Lifts.auxiliaryFormula` pairs each auxiliary unit with the root section
  over its Hilbert image. `auxiliary_eq` and `root_eq` reduce the product
  of orbital sums to the ordinary row times the product of the `ρ` values,
  since the section has sign one and `auxiliaryMu_section` evaluates the
  comparison character. This argument imposes no relation between the two
  choices of lifts beyond the prescribed projections.
* `Lifts.agreement_compare` reduces both regular equalities by
  `liftedAgreement_iff`. `Lifts.decomposes_compare` uses `decomposes_iff`
  on both presentations and `down_compared`. This compares existence of
  calibrated masses, including the singular terms, with the same `z`, `π`
  and singular measures `A`. Individual masses may change.
* For a nonempty real index set, a globally nonsquare parameter and an open
  window, `Lifts.matchesTranslates_compare` assumes a uniform decomposition
  in either presentation for the fixed global tests `f,g`. For each
  corresponding translate, regular agreement can be supplied in either
  presentation independently. The two equivalences reduce these inputs to
  `Lifts.matchesTranslates`. With the inputs of `OrbitalAverage.averaged`,
  the group and twist hypotheses, elliptic measures and test conditions,
  `Lifts.averagedMatching_compare` gives averaged matching for the same pair.

These are consequences of the local orbit comparisons and the lifted
conorm criterion. They do not construct a global orbital decomposition.
