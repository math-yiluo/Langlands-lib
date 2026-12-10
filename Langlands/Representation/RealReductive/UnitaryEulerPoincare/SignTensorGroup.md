# The tensor model of `GL_n(ℂ)` and the identification of `F`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignTensorGroup` integrates
the tensor Lie model of the module `SignTensor` to a representation of the real group
`GL_n(ℂ)`, `n = m + 1`, and proves that every representation `F` as in
`UnitaryEulerPoincareAssociationStatement` is isomorphic to it.

## Definitions and results

- `matrixMonoidRep ρ`: the representation on `ι → ℂ` of a homomorphism `ρ` into the multiplicative
  monoid of matrices; `kronHom ρ₁ ρ₂ g = ρ₁(g) ⊗ ρ₂(g)`.
- `revUnit` (the antidiagonal matrix `w`), `signatureUnit p` (the matrix `J`), and
  `twistUnit p = v = w J`, as elements of `GL_n(ℂ)`.
- `dualHom σ p`: the homomorphism `ψ(g) = v θ(g) v⁻¹` with `θ(g) = σ(g)⁻¹`. For
  `σ(X) = J X* J`, `matrixOf_dualHom` gives `ψ(g) = w (g*)⁻¹ w`, and `matrixOf_dualHom_apply`
  gives `ψ(g)_{ab} = conj((g⁻¹)_{rev b, rev a})`.
- `expCurve X t = exp(tX)` and `hasDerivAt_dualHom`: the entries of `ψ(exp tX)` have the entries of
  `-w X̄ᵀ w` as derivatives at `0`.
- `tensorHom κ σ p g = M(g) ⊗ M(ψ(g))` with `M = modelHom κ`, and `tensorRep κ σ p` the representation
  it defines on `ℂ^d ⊗ ℂ^d`.
- `hasDerivAt_tensorHom`: along `exp(tX)` the entries of `tensorHom` have the entries of
  `tensorLieMatrix κ (complexification X)` as derivatives at `0`. Here
  `complexification X = (X, X̄)`, and `-w X̄ᵀ w` is the `true` component of `tensorLieMatrix`.
- `exists_equiv_tensorRep κ σ hσ hκ F ξF hirr hhw hdiff`: if the differential `ξF` of the
  finite-dimensional representation `F` of `GL_n(ℂ)` is irreducible of highest weight
  `(κ, -w₀κ)`, then there is a linear isomorphism `e : F.Space ≃ ℂ^d ⊗ ℂ^d` with
  `e(F(g) x) = tensorRep(g)(e x)` for all `g` and `x`.

## Proof of `exists_equiv_tensorRep`

Both `ξF` and `tensorLie κ` are irreducible of highest weight `(κ, -w₀κ)` (module `SignTensor`), so
`exists_equiv_of_harrisUnitaryHighestWeight`
(`Langlands.Shimura.Unitary.HarrisUnitaryHighestWeightEquivalence`) gives an isomorphism `e` of
Lie algebra representations. Along `exp(tX)` the derivative of `F` is `ξF(complexification X)` (the
hypothesis on `F`, with `isComplexTangent_expG`), and the derivative of `tensorRep` is
`tensorLie κ (complexification X)` (`hasDerivAt_tensorHom`). As `GL_n(ℂ)` is connected
(`mem_connectedComponentOfOne_top`) with exponential Lie algebra all of `M_n(ℂ)`,
`intertwines_of_isExpLieAlgebra` (module `SignGroup`) shows that `e` intertwines the group actions.

## Sources

Item *(0)* of the derivation in the Markdown page of `UnitaryEulerPoincareAssociationStatement`:
`F(g) ≅ ξ_κ(g) ⊗ ξ_κ^∨(ḡ)`, and `g ↦ ξ_κ(J ḡ^{-T} J)` is isomorphic to `g ↦ ξ_κ^∨(ḡ)`; hence
`F ≅ ξ_κ ⊗ (ξ_κ ∘ θ)`. Here the second factor is realized as `M ∘ ψ` with `ψ` conjugate to `θ` by
`v = w J`, which makes its differential upper triangular on the antiholomorphic factor. Compare
Clozel–Labesse, *Orbital integrals and distributions*, in *On Certain L-Functions*, Clay Math. Proc.
13 (2011), §5, printed pp. 113–114, for the model `F = E ⊗ E`, `g(e₁ ⊗ e₂) = g e₁ ⊗ θ(g) e₂`.
