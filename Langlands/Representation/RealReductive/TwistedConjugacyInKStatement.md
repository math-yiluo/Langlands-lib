# Twisted conjugacy of points of `U(n)` under `GL_n(ℂ)` and under `U(n)`

Module `Langlands.Representation.RealReductive.TwistedConjugacyInKStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`TwistedConjugacyInKStatement n`, and does not prove it. It is the item S11.1‴ of the design
note `notes/representation/real-reductive-groups-design.md` (WP11), one of the geometric
inputs of steps (2) and (3) of the computation of the twisted orbital integrals of Lefschetz
functions (S11.1). It uses the vocabulary of the module
`Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` (namespace
`Langlands.Shimura.ClozelRealPlace`): `MatrixAlgebra n = Unit → M_n(ℂ)`,
`ComplexGroup n = GL_n(ℂ)` its group of units, and `compactInvolution n`, the involution
`X ↦ X*` whose unitary group is `U(n)`; and `IsTwistedConjugate` from
`Langlands.TraceFormula`.

## Statement

- **The involution.** `σ : AlgebraInvolution ℝ (MatrixAlgebra n)` is given by a Hermitian
  matrix `J` (`star J = J`) as `σ(X) = J X* J`. Since `σ` is an involution, `J² = 1`
  (`σ²(X) = J² X J²` for all `X`, so `J²` is a positive definite scalar whose square is `1`),
  so `J` is unitary. The involution of `GL_n(ℂ)` is `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), and
  `θ(k) = J k J` for `k ∈ U(n)`, so `θ` preserves `U(n)`.
- **The claim.** For `k, k' ∈ U(n) = (compactInvolution n).unitary`, if `k'` is a twisted
  conjugate of `k` under `GL_n(ℂ)` (`IsTwistedConjugate ⊤ σ.inverseUnits k k'`: `k' = x⁻¹ k θ(x)`
  for some `x ∈ GL_n(ℂ)`), then it is a twisted conjugate of `k` under `U(n)`
  (`IsTwistedConjugate (compactInvolution n).unitary σ.inverseUnits k k'`: `k' = y⁻¹ k θ(y)`
  with `y ∈ U(n)`).

No regularity is assumed: the claim holds for all points of `U(n)`.

## Sources

Clozel–Labesse 1999 (Appendice A of Labesse, *Cohomologie, stabilisation et changement de
base*, Astérisque 257), proof of Théorème A.1.1, printed p. 121, states that twisted
conjugates under `G(ℝ)` lying in `K_∞` are twisted conjugates under `K_∞`, for the twisted
classes it treats, without proof. No available source prints a proof. The route below is
derived.

## Route

Let `Θ(g) = (g*)⁻¹` be the Cartan involution, `𝔭` the Hermitian matrices, so that every
`x ∈ GL_n(ℂ)` is `x = y exp(X)` with `y ∈ U(n)`, `X ∈ 𝔭` (polar decomposition), and `exp` is
injective on `𝔭`. `Θ` commutes with `θ` (both `Θ(θ(g))` and `θ(Θ(g))` equal `J g J`), and
`dθ(X) = −σ(X) = −J X J` preserves `𝔭`.

Given `k' = x⁻¹ k θ(x)`, write `x = y exp(X)` and `k₁ = y⁻¹ k θ(y) ∈ U(n)`. Then
`k' = exp(−X) k₁ exp(dθ X)`. Applying `Θ`, which fixes `k₁` and `k'`, gives
`k' = exp(X) k₁ exp(−dθ X)`. Equating the two expressions, `exp(2X) k₁ = k₁ exp(2 dθ X)`, that
is `exp(2X) = exp(2 Ad(k₁) dθ X)` with `Ad(k₁) dθ X ∈ 𝔭`, so `X = Ad(k₁) dθ X` by injectivity
of `exp` on `𝔭`. Then `exp(−X) k₁ exp(dθ X) = exp(−X) exp(Ad(k₁) dθ X) k₁ = k₁`, so
`k' = k₁ = y⁻¹ k θ(y)`.

## Use

In the computation of the twisted orbital integrals of a Lefschetz function at a point
`δ ∈ U(n)` with regular norm (S11.1, step (3)), the twisted classes under `GL_n(ℂ)` and under
`U(n)` of the points of the twisted torus through `δ` agree, so the fibres and the Weyl
groups of the twisted Weyl integration formulas on `GL_n(ℂ)` and on `U(n)`
(`TwistedWeylIntegrationStatement`) agree.
