# Topological cohomology rows of elementary fibrations

## Statements

`ArtinElementaryFibrationLocalSystemRowsStatement`: let \(S\) and \(X\) be
locally of finite type over \(\mathbf C\), with \(S\) smooth and affine, and
let \(f : X \to S\) be a morphism over \(\mathbf C\) satisfying
`HasRelativeCurveCompactification` (module
`Langlands.Cohomology.ArtinComparison.ElementaryFibration`). Let \(R\) be a
commutative ring, \(M\) an \(R\)-module with finite underlying set and \(C\)
the constant sheaf \(M\) on \(X(\mathbf C)\). Then the right derived functors
in degrees \(\ge 2\) of the ordinary direct image along \(f(\mathbf C)\)
vanish at \(C\). The homology sheaves in degrees \(0\) and \(1\) of
`ordinaryDirectImageResolution` (the direct image of the chosen injective
resolution of \(C\)) satisfy `TopCat.Sheaf.IsFiniteLocallyConstant`: locally
on \(S(\mathbf C)\) they are constant sheaves of modules with finite
underlying set.

This is the computation in the proof of Lemme 4.5 of SGA 4, Tome 3, Exposé XI
(printed pp. 75–76, PDF pp. 78–79). There, for an elementary fibration and
coefficients \(\mathbf Z/n\), \(R^0 f_{cl*}\) is the constant sheaf,
\(R^1 f_{cl*}\) is a locally constant torsion sheaf, and \(R^q f_{cl*}\)
vanishes for \(q > 1\); the statement here allows any finite coefficient
module and asks for finite stalks in degrees \(0\) and \(1\).

The statement differs from `ArtinElementaryFibrationRowsStatement` (module
`Langlands.Cohomology.ArtinComparison.ConstantEffacementInduction`) only in
the last two conditions. That statement asks for constancy on the complex
points of pointed affine étale refinements
(`HasAffineEtaleLocalTrivializations`), whereas this one asks for classical
local constancy and involves no étale objects.

`ArtinComparisonLocalSystemInputsStatement` is the conjunction of
`ArtinElementaryFibrationNeighborhoodStatement` (module
`Langlands.Cohomology.ArtinComparison.ElementaryFibration`),
`ArtinElementaryFibrationLocalSystemRowsStatement` and
`AffineRiemannExistenceStatement` (module
`Langlands.Cohomology.ArtinComparison.ConstantEffacementDegreeOne`). This file
states these propositions and does not prove them.

## Results

- `artinElementaryFibrationRows_of_localSystemRows`: assuming
  `AffineRiemannExistenceStatement`,
  `ArtinElementaryFibrationLocalSystemRowsStatement` implies
  `ArtinElementaryFibrationRowsStatement`.
- `artinCohomologyComparison_of_localSystemInputs`:
  `ArtinComparisonLocalSystemInputsStatement` implies
  `ArtinCohomologyComparisonStatement` (module
  `Langlands.Cohomology.ArtinComparison.Statement`). For every smooth
  quasi-compact scheme over \(\mathbf C\), that statement gives a natural
  isomorphism between the étale cohomology of finite locally constant étale
  module sheaves and the ordinary cohomology of their inverse images on the
  complex points. This is Théorème 4.4(iii) of the same Exposé (printed
  pp. 74–75, PDF pp. 77–78).

## Proof

For the first result, the vanishing condition is the same in both statements.
The two local constancy conditions are converted by
`hasAffineEtaleLocalTrivializations_of_isFiniteLocallyConstant` (module
`Langlands.Cohomology.ArtinComparison.LocalSystemTrivialization`). This step
uses the smoothness of \(S\) and Riemann existence, as Théorème 4.4(i) does in
the induction step of Lemme 4.5 (printed p. 76, PDF p. 79).

The second result applies `artinCohomologyComparison_of_geometricInputs`
(module `Langlands.Cohomology.ArtinComparison.GeometricReduction`) to the
neighbourhood statement, the rows statement obtained from the first result,
and Riemann existence.
