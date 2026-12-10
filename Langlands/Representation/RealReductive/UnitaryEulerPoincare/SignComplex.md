# The sign of the extension `θ_F` for `n ≥ 1`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignComplex` proves clause
(0) of `UnitaryEulerPoincareAssociationStatement` for `n = m + 1`: there is `ε ∈ {1, -1}` with
`tr(F(δ) θ_F) = ε tr ξK(γ)` whenever the twisted norm `N δ = δ θ(δ)` is conjugate to `γ ∈ U(p, q)`.

## Results

- `twistMatrix κ p = S = (M(v⁻¹) ⊗ M(v)) P`, with `M = modelHom κ`, `v = twistUnit p = w J` and `P`
  the flip `swapMatrix` (module `SignTensor`).
- `kronecker_mul_swapMatrix_mul_kronecker`: `(A ⊗ B) P (C ⊗ D) = (AD ⊗ BC) P`.
- `twistMatrix_mul_twistMatrix`: `S² = 1`.
- `twistMatrix_mul_tensorHom`: `S T(g) = T(θ g) S` for the tensor model `T(g) = M(g) ⊗ M(ψ(g))`,
  `ψ(g) = v θ(g) v⁻¹` (module `SignTensorGroup`). Indeed
  `S T(g) = (M(v⁻¹ ψ(g)) ⊗ M(v g)) P` and `T(θ g) S = (M(θ(g) v⁻¹) ⊗ M(ψ(θ g) v)) P`, and
  `v⁻¹ ψ(g) = θ(g) v⁻¹`, `ψ(θ g) v = v g` because `θ` is an involution.
- `commute_tensorLieMatrix_of_commute`: a matrix `D` commuting with every `T(g)` commutes with every
  `tensorLieMatrix κ Y`. Differentiating `D T(exp tX) = T(exp tX) D` at `0`
  (`hasDerivAt_tensorHom`) gives commutation with `tensorLieMatrix κ (complexification X)`, and
  every `Y` is `complexification X₁ + i · complexification X₂` with
  `X₁ = (Y_false + Ȳ_true) / 2` and `X₂ = -i (Y_false - Ȳ_true) / 2`.
- `exists_eq_scalar_of_commute`: such a `D` is a scalar `μ · 1`. The centralizer of `D` is a
  subalgebra containing the generators of `adjoin_range_tensorLieMatrix`, so it is everything, and a
  matrix commuting with all matrices is scalar (`Matrix.mem_range_scalar_iff_commute_single'`).
- `sign_exists_succ`: clause (0) for `n = m + 1`, with the hypotheses of
  `UnitaryEulerPoincareAssociationStatement` on `σ`, `κ`, `(W, ξK, ξ)`, `(F, ξF)` and `θ_F`.

## Proof of `sign_exists_succ`

`κ` is decreasing (`antitone_of_isHarrisUnitaryHighestWeight`), so `exists_equiv_tensorRep`
identifies `F` with the tensor model by `e`. Let `C` be the matrix of `e θ_F e⁻¹`. The hypothesis
`θ_F F(g) = F(θ g) θ_F` gives `C T(g) = T(θ g) C`, and `θ_F² = 1` gives `C² = 1`. Then
`SC T(g) = S T(θ g) C = T(g) SC`, so `SC = μ · 1` by `exists_eq_scalar_of_commute`, and
`C = S² C = μ S`. From `C² = μ² S² = μ²` we get `μ² = 1`, so `μ = ±1`; put `ε = μ`. For the traces,

`tr(F(δ) θ_F) = tr(T(δ) C) = μ tr((M(δ) ⊗ M(ψ δ)) (M(v⁻¹) ⊗ M(v)) P)
  = μ tr(M(δ v⁻¹) M(ψ(δ) v)) = μ tr M(δ θ(δ)) = μ tr M(N δ)`

by `LinearMap.trace_conj'` and `trace_kronecker_mul_swapMatrix`, since
`δ v⁻¹ ψ(δ) v = δ θ(δ)`. If `N δ = c⁻¹ γ c`, then `tr M(N δ) = tr M(γ)` by the cyclicity of the trace,
and `tr M(γ) = tr ξK(γ)` by `trace_eq_modelHom_unitary` (module `SignUnitary`).

## Sources

Item *(0)* of the derivation in the Markdown page of `UnitaryEulerPoincareAssociationStatement`
(Schur's lemma for `θ_F T⁻¹`, `θ_F = ε T`, `tr((X ⊗ Y) T) = tr(XY)`). The trace computation for the
flip extension is in Clozel–Labesse, *Orbital integrals and distributions*, in *On Certain
L-Functions*, Clay Math. Proc. 13 (2011), §5, printed pp. 113–114, and the sign appears in Clozel,
*Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), printed p. 125 (twisted orbital integrals at elliptic norms are, up to
sign, the character of the descended representation of `U`). Here Schur's lemma is applied to the
irreducible Lie algebra representation through Burnside's theorem, since only the differential of
`F` is assumed irreducible.
