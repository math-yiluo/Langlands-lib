# Elliptic regularity for families of word vectors

Module: `Langlands.Representation.RealReductive.WordVectorAnalytic`.

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group, `π` a Fréchet representation
of `G` on `V`, `Y` a basis `Y₀, …, Y_{N-1}` of `𝔤 = R.lieAlgebra`, and
`P(s) = exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})` the product of one-parameter subgroups
(`R.productChart Y s`, module `ProductExpChart`). A family of word vectors is a map
`φ : List (Fin N) → V` such that for every `X ∈ 𝔤` and every word `w` the vector `φ w` has Lie
derivative `∑ₐ (Y.repr X a) φ (a :: w)` along `X` (`HasLieDerivativeFrechet R π X`). Two
examples: `φ w = dπ(1 ⊗ Y_{w₀}) ⋯ dπ(1 ⊗ Y_{w_last}) u` for a Harish-Chandra module `dπ` of `π`,
and `φ w = T (dπ(1 ⊗ Y_{w₀}) ⋯ u)` for a linear map `T` into the smooth vectors of another
representation that carries `dπ(1 ⊗ X)` to the Lie derivative along `X`.

## Main result

`analyticAt_wordVectorFun_nil`: if moreover
`∑_{j ≤ m} c j • ∑_{i : Fin j → Fin N} φ (squareWord i) = 0` with `c m ≠ 0` (a polynomial
relation in the formal Laplacian `∑ₐ Yₐ²`; `squareWord i` is the word `i₀ i₀ i₁ i₁ ⋯`), then for
every continuous complex-linear functional `F` on `V` the coefficient
`s ↦ F (π(P(s)) φ [])` (`wordVectorFun R π Y F φ []`) is real analytic at `0`, read on
`EuclideanSpace ℝ (Fin N)` through `EuclideanSpace.equiv`.

## Proof

The coefficients `wordVectorFun R π Y F φ w` of all words `w` are treated together.

- `hasDerivAt_wordVectorFun`: the `j`-th partial derivative at `s` of the coefficient of `w` is
  `∑ₐ chartCoeff Y s j a • (coefficient of a :: w)(s)`. Moving `sⱼ` multiplies `P(s)` on the right
  by `exp (ε Ad(B⁻¹) Yⱼ)` with `B` the tail of the product (`productChart_update_add`), and
  `chartCoeff Y s j a` are the coordinates of `Ad(B⁻¹) Yⱼ` in the basis `Y`.
- `continuous_wordVectorFun`, `hasFDerivAt_wordVectorFun`, `contDiff_wordVectorFun`: the
  coefficients are continuous; their partial derivatives are combinations of coefficients of
  longer words with the analytic functions `chartCoeff Y · j a` as coefficients
  (`analyticAt_chartCoeff`), so they are differentiable and `C^∞`
  (`Langlands.Analysis.hasFDerivAt_of_hasDerivAt_update`,
  `Langlands.Analysis.contDiff_of_hasDerivAt_update`).
- `wordVectorFun_cons_eq_fderiv`: let `J(s)` be the linear map with
  `(J(s) u)_a = ∑ⱼ chartCoeff Y s j a • u_j`, i.e. the matrix with entry `J(s)_{aj} =
  chartCoeff Y s j a` in row `a` and column `j` (`R.chartJacobian` of `KFiniteAnalytic`). Where
  `J(s)` is invertible, the coefficient of `i :: w` is the derivative of the coefficient of `w`
  along the vector field `Vᵢ = R.chartField Y i` of `KFiniteAnalytic`, `Vᵢ(s) = J(s)⁻¹ eᵢ`.
- `sum_wordVectorFun_squareWord`: applying `F ∘ π(P(s))` to the relation gives the same relation
  among the coefficients at every point.
- `analyticAt_wordVectorFun_nil` applies the elliptic regularity theorem
  `Langlands.Analysis.analyticOnNhd_of_squareSum_polynomial` on the open set where `J` is
  invertible, which contains `0` (`chartJacobian_zero`); the fields `Vᵢ` are analytic and span the
  tangent space there (`analyticOnNhd_chartField`, `chartField_span`).

This is the proof of `analyticAt_chartWordFun_nil` of
`Langlands.Representation.RealReductive.KFiniteAnalytic`, with the word vectors `φ w` in place of
the iterates of a Harish-Chandra module `dπ` and the polynomial relation taken as a hypothesis
instead of being derived from admissibility.
