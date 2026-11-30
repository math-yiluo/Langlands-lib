# Normal form of semilinear involutions of matrix algebras over division rings

This module proves that every involution of the second kind on a matrix algebra
`Matrix ι ι D` over a central division algebra `D` is the adjoint involution of a
hermitian form: it has the form `X ↦ G * (X.map θ)ᵀ * G⁻¹` for an involution `θ` of
`D` of the same kind and an invertible matrix `G` with `(G.map θ)ᵀ = G`.

Throughout, `L` is a field, `σ : L →+* L` is a ring endomorphism, and "nontrivial" means
the hypothesis `hσ : ∃ ω, σ ω ≠ ω`. As in `Langlands.Algebra.CentralSimple.MatrixSemilinearInvolution`,
a map `τ : A → A` of an `L`-algebra is a *`σ`-semilinear involution* when it is additive,
anti-multiplicative (`τ (x * y) = τ y * τ x`), involutive, and satisfies
`τ (algebraMap L A c) = algebraMap L A (σ c)`; these conditions are stated as separate
hypotheses and conclusions.

## Statements

- `transpose_map_mul`. For an additive map `θ : D → D` with `θ (x * y) = θ y * θ x`
  and square matrices `X`, `Y` over the ring `D`,
  `((X * Y).map θ)ᵀ = (Y.map θ)ᵀ * (X.map θ)ᵀ`.
- `exists_twist_element`. Let `D` be a division `L`-algebra and `σ` nontrivial. Let
  `θ₀ : D → D` be additive, anti-multiplicative, with
  `θ₀ (algebraMap L D c) = algebraMap L D (σ c)`. Let `a ≠ 0` satisfy
  `θ₀ (θ₀ x) = a * x * a⁻¹` for all `x` and `θ₀ a = a⁻¹`. Then some `b ≠ 0` has
  `θ₀ b = a * b`. (With such `b`, the map `x ↦ b * θ₀ x * b⁻¹` is involutive; this is
  how the main theorem uses it.)
- `exists_hermitian_normalForm` (main result). Let `ι` be finite, nonempty, with
  decidable equality, let `D` be a division `L`-algebra with `Algebra.IsCentral L D`,
  and let `σ` be nontrivial. Let `τ` be a `σ`-semilinear involution of
  `Matrix ι ι D`, where `L` acts through the scalar matrices
  `algebraMap L (Matrix ι ι D)`. Then there are a map `θ : D → D` and a unit `G` of
  `Matrix ι ι D` such that `θ` is a `σ`-semilinear involution of `D`,
  `((G : Matrix ι ι D).map θ)ᵀ = G`, and `τ X = G * (X.map θ)ᵀ * G⁻¹` for every `X`.

The private lemmas `scalar_mul_single`, `single_mul_scalar`, `transpose_map_scalar` and
`transpose_map_conj` are entrywise identities about scalar matrices
`scalar ι d` and matrix units `single i j 1` used in the main proof.

## Proofs

**`transpose_map_mul`.** Entrywise: `θ` commutes with the finite sum defining a matrix
product because it is additive, and reverses each product of entries.

**`exists_twist_element`.** This is the first half of the twist lemma
`exists_involution_of_sq_eq_conj` of `Langlands.Algebra.CentralSimple.MatrixSemilinearInvolution`,
stated so that it returns the element. As there, `θ₀ 1 = 1`, `θ₀ x⁻¹ = (θ₀ x)⁻¹`,
`σ (σ c) = c` and `θ₀ a⁻¹ = a`. The map `φ x = a⁻¹ * θ₀ x` is additive, `σ`-semilinear
for scalars and involutive. A nonzero fixed vector `b` of `φ` is `1 + φ 1` if this is
nonzero, and otherwise `ω + σ ω * φ 1 = ω - σ ω` for `ω` with `σ ω ≠ ω`. Then
`φ b = b` means `θ₀ b = a * b`.

**`exists_hermitian_normalForm`.** Write `E i j = single i j 1` for the matrix units and
fix an index `i₀`.

1. *Conjugating the matrix units.* The matrices `F i j = τ (E j i)` multiply like matrix
   units, `F i j * F k l = if j = k then F i l else 0`, and `∑ i, F i i = τ 1 = 1`. The
   Murray–von Neumann lemma `exists_mul_eq_single_of_antiHom` gives `y`, `z` with
   `z * y = E i₀ i₀` and `y * z = F i₀ i₀`. Put `U = ∑ i, F i i₀ * y * E i₀ i` and
   `U' = ∑ j, E j i₀ * z * F i₀ j`. Then `F k l * U = U * E k l`, `U * U' = 1` and
   `U' * U = 1`.
2. *The transported map.* `T X = U' * τ X * U` is additive, anti-multiplicative,
   restricts to `σ` on scalars, and `T (E j i) = E i j`. Since a matrix commuting with
   all `E i j` is scalar (`mem_range_scalar_iff_commute_single'`), `T` maps the scalar
   matrix `scalar ι d` to a scalar matrix `scalar ι (θ₀ d)`. This defines
   `θ₀ : D → D`, which is additive, anti-multiplicative and restricts to `σ` on `L`.
   Writing a matrix as `∑ scalar ι (X i j) * E i j` gives `T X = (X.map θ₀)ᵀ`.
3. *The square of `θ₀`.* With `V = U' * τ U` and `V' = τ U' * U` one has `V * V' = 1`,
   `V' * V = 1` and `T (T X) = V * X * V'`. Taking `X = E i j` shows that `V` commutes
   with all matrix units, so `V = scalar ι v`, `V' = scalar ι v⁻¹`. Hence
   `θ₀ (θ₀ x) = v * x * v⁻¹`, and `T V = V'` gives `θ₀ v = v⁻¹`.
4. *Twisting.* `exists_twist_element` gives `b ≠ 0` with `θ₀ b = v * b`, and
   `θ x = b * θ₀ x * b⁻¹` is a `σ`-semilinear involution of `D`. Write
   `X^⋆ = (X.map θ)ᵀ`; this is an anti-multiplicative involution of `Matrix ι ι D`
   restricting to `σ` on scalars, and `(X.map θ₀)ᵀ = scalar ι b⁻¹ * X^⋆ * scalar ι b`.
   So `τ X = G₁ * X^⋆ * G₁⁻¹` with `G₁ = U * scalar ι b⁻¹`.
5. *Hermitian rescaling.* Applying `τ (τ X) = X` shows that `C = G₁^⋆ * G₁⁻¹` commutes
   with every matrix. Its entry is then central in `D`, so `C` is the scalar
   `algebraMap L _ c₀` by centrality of `D` over `L`. Thus `G₁^⋆ = c₀ * G₁`, and
   applying `⋆` again gives `c₀ * σ c₀ = 1`. A nonzero `μ` with `c₀ * σ μ = μ` is
   `1 + c₀` if `c₀ ≠ -1`, and `ω - σ ω` if `c₀ = -1`. Then `G = μ * G₁` satisfies
   `G^⋆ = σ μ * c₀ * G₁ = G`, and conjugation by `G` equals conjugation by `G₁` since
   `μ` is a central scalar.

## Provenance

Internal; derived. The result is the second-kind case of Knus, Merkurjev, Rost and
Tignol, *The Book of Involutions* (1998), Theorem (4.2)(2), printed p.43 (PDF p.66):
involutions of the second kind on `End_E(M)` restricting to `θ` on the center are the
adjoint involutions of nonsingular hermitian forms. The book identifies `A` with
`M_r(D)`, uses an involution of `D` given by Theorem (3.1), and applies the
Skolem–Noether theorem to `σ ∘ ⋆`. This module replaces Skolem–Noether by an explicit
conjugation built from the matrix units and the Murray–von Neumann lemma
`exists_mul_eq_single_of_antiHom`, and obtains the involution of `D` by the twist of
`Langlands.Algebra.CentralSimple.MatrixSemilinearInvolution`. Only centrality of `D` over
`L` is assumed; finite dimensionality is not used.
