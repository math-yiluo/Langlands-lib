# Projective embedding of a polarized complex torus by theta functions: proof

Module `Langlands.AbelianScheme.ComplexTorusThetaEmbeddingProof`, namespace
`Langlands.AbelianScheme`.

`Langlands.AbelianScheme.complexTorusThetaEmbedding` proves
`Langlands.AbelianScheme.ComplexTorusThetaEmbeddingStatement` (module
`Langlands.AbelianScheme.ComplexTorusThetaEmbeddingStatement`): for a discrete full lattice
`Λ ⊆ ℂ^d` with an integral Riemann form there are entire functions `θ₀, …, θ_N` on `ℂ^d` without
common zero, whose values at `z` and `w` are proportional exactly when `z - w ∈ Λ`, and whose
derivative at any `z` sends no nonzero vector into the line `ℂ θ(z)`. The functions are a basis
of the theta functions of `3 H`, where `H` is the positive definite hermitian form of the
Riemann form, as in the theorem of Lefschetz.

## Results

- `ThetaForm.apply_eq_sum_repr`: for a finite basis `b` of `H.thetaSpace` and a theta function
  `f`, `f z = ∑ᵢ (b.repr f)ᵢ (b i) z`.
- `ThetaForm.exists_embedding_with_factor`: the basis has the four embedding properties and
  satisfies `θ(z + u) = (3 H).factor u z • θ(z)` for every period `u`.
- `ThetaForm.exists_embedding`: for `H : ThetaForm Λ` with `Λ` a discrete full lattice, the four
  properties of the statement hold for some `N` and `θ`.
- `complexTorusThetaEmbedding : ComplexTorusThetaEmbeddingStatement`.

## Lean proof

`complexTorusThetaEmbedding` applies `exists_embedding` to the form `ThetaForm.ofRiemann R`
(module `Langlands.AbelianScheme.ThetaFunctions.Basic`) of the given Riemann form `R`, namely
`H(x, y) = 2 (B(x, i y) - i B(x, y))` with `B = R.realForm`. It is positive definite, and its
imaginary part `-2 B` takes even integer values on `Λ`.

`exists_embedding_with_factor` works with `H₃ = 3 H` (`H.scale 3`). Its space of theta functions is finite
dimensional (`finiteDimensional_thetaSpace`, module
`Langlands.AbelianScheme.ThetaFunctions.FiniteDimensional`) and nonzero
(`exists_mem_scale_three_ne_zero`, module `Langlands.AbelianScheme.ThetaFunctions.Existence`),
so it has dimension `N + 1` for some `N` and a basis `b` indexed by `Fin (N + 1)`
(`Module.finBasisOfFinrankEq`). Put `θ z = (b 0 z, …, b N z)`. By `apply_eq_sum_repr`, every
theta function `φ` of `3 H` is a fixed linear combination of the coordinates of `θ`, and so is
its derivative. The common functional equation holds coordinatewise because every basis
function belongs to the theta space of `H₃`.

1. `θ` is differentiable because each basis function is.
2. No common zero: for each `z` some theta function of `3 H` is nonzero at `z`
   (`exists_mem_scale_three_ne_zero`), so `θ z = 0` is impossible.
3. If `θ w = c • θ z`, then `φ w = c φ z` for every theta function `φ` of `3 H`, and
   `sub_mem_of_forall_eq_mul` (module `Langlands.AbelianScheme.ThetaFunctions.Separation`)
   gives `w - z ∈ Λ`, hence `z - w ∈ Λ`. Conversely, if `z - w ∈ Λ`, the functional equation for
   `u = w - z ∈ Λ` gives `θ w = H₃.factor (w - z) z • θ z`.
4. The derivative of `θ` is computed coordinatewise (`fderiv_pi`). If
   `fderiv ℂ θ z v = c • θ z`, then `Dφ(z) v = c φ(z)` for every theta function `φ` of `3 H` (by
   linearity of the derivative of the linear combination), and
   `eq_zero_of_forall_fderiv_eq_mul` (module
   `Langlands.AbelianScheme.ThetaFunctions.Immersion`) gives `v = 0`.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Supporting modules

- `Langlands.Analysis.SeveralComplex.EntireIdentity`: smoothness of holomorphic functions on
  finite-dimensional spaces, the identity theorem, density of the nonvanishing set, and a
  Wronskian criterion for proportionality.
- `Langlands.AbelianScheme.ThetaFunctions.Basic`: the structure `ThetaForm` (positive definite
  hermitian forms with even integral imaginary part on `Λ`), the spaces `thetaSpace` of theta
  functions, the theorem of the square for theta functions (`tripleProduct_mem`), and the form
  `ofRiemann` of a Riemann form.
- `Langlands.AbelianScheme.ThetaFunctions.Existence`: a nonzero theta function given by a
  convergent series, and the absence of common zeros of the theta functions of `3 H`.
- `Langlands.AbelianScheme.ThetaFunctions.FiniteDimensional`: finite dimension of the spaces of
  theta functions, by a Schwarz-lemma argument.
- `Langlands.AbelianScheme.ThetaFunctions.Separation`: theta functions of `3 H` separate points
  of `ℂ^d / Λ`.
- `Langlands.AbelianScheme.ThetaFunctions.Immersion`: theta functions of `3 H` separate tangent
  vectors.

## Relation to the source

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970; literature ID
`mumford-abelian-varieties-full-scan`, SHA-256
`9541a2e454c78920d4a41b4a78cac36544cd83e99bd1a221e55f25e3f247dcc3`. Chapter I, §3, theorem of
Lefschetz, proof of (2) ⇒ (3) for `n = 3` (printed pp. 30–33, PDF pp. 20–21). The Lean proof
follows its structure: theta functions for `3 H` built as triple products have no common zero;
proportional values at `z₁`, `z₂` force `z₁ - z₂ ∈ U`; tangent vectors are separated. It
differs from the source in these points.

- It uses the semi-character `α = 1`, which is allowed because the form `ofRiemann R` has even
  imaginary part on `Λ` (Mumford allows any `α`).
- A nonzero theta function is the series `θ₀` of the module `Existence` rather than an element
  of a space of known dimension, and the space of theta functions is shown finite dimensional
  without computing its dimension `√(det E)`.
- Mumford's logarithmic derivatives are replaced by Wronskian arguments, which keep all
  functions holomorphic.
- To exclude `z₂ - z₁ ∉ U`, Mumford compares the dimensions of the spaces of theta functions for
  `U` and for the larger lattice `U + ℤ σ`; the Lean proof instead translates a theta function by
  a vector `τ` with `Im H(τ, U) ⊆ ℤ` and `Im H(τ, σ) ∉ ℤ` and compares multipliers.
- For tangent vectors, instead of integrating the affine function `D(log θ)` along a line, it
  differentiates the functional equation of `θ` and uses that a complex linear form cannot agree
  with the conjugate linear form `π H(v, ·)` on the lattice unless `v = 0`.

The statement does not claim, and the proof does not show, that the induced map of the torus
is a closed embedding as a complex submanifold; this follows from injectivity and immersivity
because the torus is compact, but neither the statement nor this module records it.
