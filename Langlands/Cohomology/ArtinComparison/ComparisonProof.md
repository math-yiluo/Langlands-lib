# Artin's comparison theorem for smooth complex schemes

`artinCohomologyComparison` proves `ArtinCohomologyComparisonStatement`. It gives a natural
isomorphism from étale cohomology to the ordinary cohomology of the classical inverse image
for finite locally constant étale module sheaves on smooth finite type complex schemes
(SGA 4, Tome 3, Exposé XI, Théorème 4.4(iii)). [Statement](Statement.md)

The proof applies `artinCohomologyComparison_of_localSystemInputs` to the following three
results. [LocalSystemRows](LocalSystemRows.md)

- `artinElementaryFibrationNeighborhood` gives pointed Zariski neighbourhoods that are
  elementary fibrations over smooth affine bases (SGA 4, Exposé XI, Proposition 3.3).
  [ElementaryFibrationProof](ElementaryFibrationProof.md)
- `artinElementaryFibrationLocalSystemRows` gives the classical cohomology rows of an
  elementary fibration with finite constant coefficients.
  [LocalSystemRowsProof](LocalSystemRowsProof.md)
- `AffineRiemannExistenceStatement` is Riemann existence for finite coverings of the complex
  points of smooth affine schemes. Following the proof of SGA 1, Exposé XII, Théorème 5.1,
  `affineRiemannExistence_of_normalCrossings` combines compactification with Riemann
  existence for complements of normal crossings divisors.
  [NormalCrossingsRiemannExistence](NormalCrossingsRiemannExistence.md)

  - `smoothAffineNormalCrossingsCompactification` gives a smooth proper compactification
    with strict normal crossings boundary.
  - `normalCrossingsComplementRiemannExistence_of_boundedFunctions` gives Riemann existence
    on the complement of the boundary from two results. The first is local freeness of
    bounded holomorphic functions, `normalCrossingsLocallyFreeBoundedFunctions`. The second
    is algebraization of the resulting finite analytic algebra,
    `locallyFreeBoundedFunctionsAlgebraization_of_properGAGA`.

The proper GAGA input of the algebraization is `properFiniteLocallyFreeGAGA_of_frames`. It
takes two arguments. The first is an algebraic frame atlas from
`properAnalyticAlgebraFrameAtlasReduction`, which uses the algebraization of holomorphic
vector bundles via `properAnalyticLocallyFreeAlgebraizationReduction`. The reduction combines
`properAnalyticLocallyFreeQuotient` with `properAnalyticLocallyFreeHomAlgebraization`.
The second argument is the algebraicity of holomorphic cocycle sections,
`properAlgebraicCocycleSections`. [ProperLocallyFreeQuotientProof](ProperLocallyFreeQuotientProof.md)
