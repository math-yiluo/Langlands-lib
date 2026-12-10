# The sign of the extension `θ_F` for every `n`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.Sign` proves clause (0) of
`Langlands.RealReductive.UnitaryEulerPoincareAssociationStatement` for every `n`: there is
`ε ∈ {1, -1}` with `tr(F(δ) θ_F) = ε tr ξK(γ)` whenever `N δ` is conjugate to `γ ∈ U(p, q)`.

## Results

- `exists_span_eq_top_of_irreducible ρ h`: an irreducible representation of a Lie algebra with one
  element is a line: there is `v ≠ 0` spanning the space. The Lie algebra acts by `0`, so every
  subspace is stable; the line through a nonzero vector is then the whole space.
- `sign_exists_zero`: the case `n = 0`. The Lie algebras `HarrisUnitaryLieAlgebra 0 I` have one
  element, so `W` and `F.Space` are lines. On the line `F.Space`, `θ_F = μ · 1` with `μ² = 1` because
  `θ_F² = 1`. The groups `GL_0(ℂ)` and `U(0, 0)` are trivial, so `δ = 1` and `γ = 1`, and both traces
  reduce to `tr(θ_F) = μ` and `tr(1_W) = 1`. Take `ε = μ`.
- `sign_exists`: for every `n`, by cases: `sign_exists_zero` for `n = 0` and `sign_exists_succ`
  (module `SignComplex`) for `n = m + 1`.

## Sources

Item *(0)* of the derivation in the Markdown page of `UnitaryEulerPoincareAssociationStatement`; for
`n ≥ 1` see the Markdown page of the module `SignComplex`. The case `n = 0` is degenerate and is
treated directly.
