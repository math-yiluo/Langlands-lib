# Reduction of the cohomology rows of elementary fibrations to topological inputs

`ArtinElementaryFibrationLocalSystemRowsReductionStatement` is the implication

`ElementaryFibrationLocalTrivialityStatement → PuncturedCurveCohomologyStatement →
ArtinElementaryFibrationLocalSystemRowsStatement`.

The two hypotheses are the propositions of the module `ElementaryFibrationTopology`:

- `ElementaryFibrationLocalTrivialityStatement`: for a morphism `f : X → S` of complex schemes
  locally of finite type, with `S` smooth over `ℂ` and `HasRelativeCurveCompactification
  f.left`, every complex point of `S` has an open neighbourhood `V` over which `f(ℂ)` is
  homeomorphic, over `V`, to a product projection `V × F → V`.
- `PuncturedCurveCohomologyStatement`: for a complex scheme `Y` locally of finite type with
  `HasRelativeCurveCompactification Y.hom`, and a module `M` with finite underlying set over a
  commutative ring `R`, the ordinary cohomology of the constant sheaf `M` on `Y(ℂ)` vanishes in
  degrees at least two and is finite in degrees zero and one.

The conclusion is `ArtinElementaryFibrationLocalSystemRowsStatement` of the module
`LocalSystemRows`. For `f : X → S` as above with `S` moreover affine, and `M` a module with
finite underlying set over a commutative ring `R`, consider the constant sheaf `C` of `M` on
`X(ℂ)` and the ordinary direct image `D` along `f(ℂ)`. The right derived functors of `D` vanish
on `C` in degrees at least two. The cohomology sheaves in degrees zero and one of the direct
image of an injective resolution of `C` (`ordinaryDirectImageResolution`) are finite locally
constant sheaves of modules on `S(ℂ)`.

## Source

SGA 4, Tome 3 (LNM 305, 1973), Exposé XI, proof of Lemme 4.5, printed pp. 75–76, and
Variante 4.6, printed p. 77 (literature `sga4-1973-tome3-deligne-xvii-original-scan`, PDF
pp. 78–80). There the rows are computed for coefficients `ℤ/n`. Variante 4.6 states that
`X(ℂ) → S(ℂ)` is a locally trivial fibre space whose fibres are the complex points of smooth
connected non-complete curves. These fibres have cohomology only in degrees zero and one. Local
triviality over a base whose points have arbitrarily small contractible neighbourhoods then
makes the higher direct images locally constant with stalks the fibre cohomology. This file
states the implication and does not prove it; its two hypotheses are the classical inputs of
that argument, with a finite coefficient module `M` in place of `ℤ/n`.
