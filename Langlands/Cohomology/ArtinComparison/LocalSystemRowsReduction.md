# Cohomology rows of elementary fibrations from local triviality and fibre cohomology

`artinElementaryFibrationLocalSystemRowsReduction` proves
`ArtinElementaryFibrationLocalSystemRowsReductionStatement` (module
`LocalSystemRowsReductionStatement`). Local triviality of elementary fibrations on complex
points (`ElementaryFibrationLocalTrivialityStatement`) and the cohomology of punctured curves
(`PuncturedCurveCohomologyStatement`) imply the classical cohomology rows of elementary
fibrations (`ArtinElementaryFibrationLocalSystemRowsStatement`).

## The proof

Fix `f : X → S` with `S` smooth and affine over `ℂ`, `HasRelativeCurveCompactification f.left`,
and a module `M` with finite underlying set over a commutative ring `R`. Let `C` be the
constant sheaf of `M` on `X(ℂ)`, `D` the ordinary direct image along `π = f(ℂ)` (additive by
`ordinaryPushforward_additive`), and `I` the chosen injective resolution of `C`. The complex
`ordinaryDirectImageResolution S X f R C` is the direct image `π_* I`, which is
`LocallyTrivialDirectImage.directImageComplex π R I`.

`LocallyTrivialDirectImage.directImage_rows` is applied to `π`, to `I`, and to the
identification of `C` with the sheaf of locally constant `M`-valued functions
(`OpenRestriction.constantSheafIso`). Its two hypotheses are supplied as follows.

- Contractible basis: every neighbourhood of a point of `S(ℂ)` contains an open contractible
  neighbourhood of it, since `S` is smooth over `ℂ`
  (`exists_isOpen_contractibleSpace_complexPoints`, module `SmoothComplexContractibleBasis`).
- Local triviality with good fibres: for a point `b` of `S(ℂ)`,
  `ElementaryFibrationLocalTrivialityStatement` gives an open `V ∋ b` and a homeomorphism of
  `π⁻¹(V)` with `V × F` over `V`. The model fibre `F` is homeomorphic to the fibre `π⁻¹{b}`
  (`LocallyTrivialDirectImage.fibreHomeomorph`). `fibre_lcCohomology` (module
  `ElementaryFibrationFibre`) applies `PuncturedCurveCohomologyStatement` to the
  scheme-theoretic fibre over `b`. That fibre has relative curve compactification data, and its
  complex points are `π⁻¹{b}`. So the cohomology of `F` with locally constant coefficients
  vanishes in degrees at least two and is finite in degrees zero and one.

`directImage_rows` then says that the cohomology sheaves of `π_* I` vanish in degrees at least
two and are finite locally constant in degrees zero and one. The last two are the degree-zero
and degree-one conditions of the target. For the first, `InjectiveResolution.isoRightDerivedObj`
identifies `(D.rightDerived (i + 2)).obj C` with the cohomology of `π_* I` in degree `i + 2`.

## Relation to the source

SGA 4, Tome 3, Exposé XI, Variante 4.6 (printed p. 77) states that `X(ℂ) → S(ℂ)` is a locally
trivial fibre space whose fibres are the complex points of smooth connected non-complete
curves. The proof of Lemme 4.5 (printed pp. 75–76) computes the rows through proper base change
and the Leray spectral sequence for `X ⊆ P → S`. The proof here instead follows the
local-triviality route of Variante 4.6. On a contractible trivializing open `W` the cohomology of
`π⁻¹(W) ≅ W × F` is that of `F`, by homotopy invariance (module
`LocallyConstantHomotopyInvariance`). This identification is compatible with restriction, so
the cohomology sheaves of `Rπ_* C` are locally constant with the fibre cohomology as stalks
(modules `HomologyPresheafStalks`, `OpenRestrictionCohomology` and
`LocallyTrivialDirectImage`).
