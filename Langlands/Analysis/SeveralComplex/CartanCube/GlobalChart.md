# Polynomial coordinates as a global holomorphic chart

Module `Langlands.Analysis.SeveralComplex.CartanCube.GlobalChart`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

Let `X : Over (Spec ℂ)` be an affine complex scheme and `Φ : MvPolynomial σ ℂ ≃ₐ[ℂ]
AffineCoordinateRing ℂ X` an identification of its ring of global functions with a polynomial
ring, `σ` finite. Evaluating the global functions `Φ (X j)` identifies the complex points of `X`
with `ℂ^σ`, and holomorphy on the complex points (`IsComplexAnalyticAt`) is complex analyticity
in these coordinates.

## Results

- `analyticAt_localValue_of_forall_top`: on an affine complex scheme `R`, let `z : E → RationalPoint ℂ R`
  be continuous at `v`, and suppose the values `localValue R ⊤ a (z w)` of all global functions
  `a` are analytic in `w` at `v`. Then for every open `U` containing the point `z v` and every
  section `a` over `U`, the values `localValue R U a (z w)` are analytic at `v`.
- `analyticAt_aeval_pi`: the evaluation `w ↦ MvPolynomial.aeval w P` of a polynomial is analytic.
- `polyCoord Φ : complexPoints X ≃ₜ (σ → ℂ)`, with
  `polyCoord_apply : polyCoord Φ y j = affineSchemePointEquiv ℂ X ℂ y (Φ (X j))`.
- `complexLocalValue_top_eq_aeval`: the value at a complex point `y` of a global function `a` is
  `MvPolynomial.aeval (polyCoord Φ y) (Φ.symm a)`; in particular the value of `Φ (X j)` is
  `polyCoord Φ y j` (`complexLocalValue_top_X`).
- `isComplexAnalyticAt_comp_polyCoord`: if `f : (σ → ℂ) → ℂ` is analytic at `polyCoord Φ y`,
  then `f ∘ polyCoord Φ` is `IsComplexAnalyticAt` at `y`.
- `analyticAt_comp_polyCoord_symm`: if `g` is `IsComplexAnalyticAt` at `(polyCoord Φ).symm x`,
  then `g ∘ (polyCoord Φ).symm` is analytic at `x`.
- `holChartOfPoly Φ : HolChart X σ`: the holomorphic chart with domain `Y = ⊤`, range `⊤`,
  `toFun = (polyCoord Φ).symm` and `invFun = polyCoord Φ`.

## Proofs

`polyCoord Φ` is the composite of the bijection between complex points and `ℂ`-algebra maps out
of the global functions (`affineSchemePointEquiv`), precomposition with `Φ`, and the
identification of algebra maps out of `ℂ[σ]` with their values on the variables; it is a
homeomorphism because the point topology of an affine scheme is the one induced by evaluation of
global functions (`schemePointTopology_eq_affine`). `isComplexAnalyticAt_comp_polyCoord`
exhibits `f ∘ polyCoord Φ` near `y` as the analytic function `f` of the finitely many global
functions `Φ (X j)`. For `analyticAt_comp_polyCoord_symm`, `IsComplexAnalyticAt` writes `g` near
the point as an analytic function of finitely many local sections; the values of global
functions along `(polyCoord Φ).symm` are polynomial evaluations, hence analytic, and
`analyticAt_localValue_of_forall_top` passes to the local sections, which near the point are
quotients `a / fⁿ` of global functions on a basic open set.
