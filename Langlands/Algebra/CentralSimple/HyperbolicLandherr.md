# Hyperbolic idempotents of algebras with unitary involution over number fields

Module: `Langlands.Algebra.CentralSimple.HyperbolicLandherr`.

Let `E/F` be a separable quadratic extension of a totally complex number field and `B` a
central simple `E`-algebra with an involution `τ` of the second kind. This module shows that
`B` contains an idempotent `e` with `τ e = 1 - e`, together with a unit `P` exchanging `e`
and `1 - e`, provided that `B ≅ M_r(D)` with `r` even comes with a "hyperbolic twist" (built
here from the normal form of involutions of matrix algebras) and that a norm condition holds
at the finite places where `E/F` does not split. The global input is Landherr's theorem
(`numberFieldLandherr`, module `Langlands.Algebra.CentralSimple.NumberFieldLandherr`), whose
local hypotheses are supplied by the modules
`Langlands.Algebra.CentralSimple.HyperbolicLocalSolution` (split and infinite places) and
`Langlands.Algebra.CentralSimple.HyperbolicNonsplitLocal` (nonsplit finite places).

Notation: `FirstKindInvolution F B` (module `Langlands.GroupScheme.Quaternionic.Involution`) is
the type of `F`-linear, anti-multiplicative, involutive maps of the `F`-algebra `B`.
`halfIdempotent r` and `halfComplement r` are the diagonal idempotents of `M_r(D)` with entries
`1` at the indices `i < r / 2`, respectively `i ≥ r / 2` (module
`Langlands.Algebra.CentralSimple.HyperbolicNonsplitLocal`). `conjugation F E` is the
nontrivial automorphism of `E/F` (module `Langlands.GroupScheme.Examples.SU3RootParametersQuadratic`)
and `skewSq F E ∈ F` is the square `d` of a chosen nonzero `√d = skewRoot F E` with
`conjugation F E √d = -√d` (module `Langlands.Algebra.CentralSimple.LandherrQuadraticData`). For a finite place `v` with `d` nonsquare in `F_v`, `nonsplitField F E F_v` is
`F_v(√d)`, `nonsplitAlg F E B F_v` is `F_v(√d) ⊗_E B`, `nonsplitInvolution F E B F_v τ` the
involution of it corresponding to `id ⊗ τ`, `nonsplitConjHom F E F_v` the conjugation of
`F_v(√d)` over `F_v`, and `Landherr.ct c X = (X.map c)ᵀ` (modules
`Langlands.Algebra.CentralSimple.LandherrNonsplit`,
`Langlands.Algebra.CentralSimple.LandherrNonsplitLocal` and
`Langlands.Algebra.CentralSimple.LandherrHermitianUnitary`).

## Statements

- `revMatrix r`: the antidiagonal permutation matrix of `M_r(D)` over a ring `D`, with entries
  `1` at `(i, rev i)` and `0` elsewhere.
  `revMatrix_mul_self`: `revMatrix r * revMatrix r = 1`.
  `revMatrix_mul_halfIdempotent`: for even `r`,
  `revMatrix r * halfIdempotent r = halfComplement r * revMatrix r`.
- `transpose_map_revMatrix`, `transpose_map_halfIdempotent`: for any map `θ : D → D` with
  `θ 0 = 0` and `θ 1 = 1`, `((revMatrix r).map θ)ᵀ = revMatrix r` and
  `((halfIdempotent r).map θ)ᵀ = halfIdempotent r`.
- `exists_hyperbolic_twist_matrix`. Let `L` be a field, `D` a division `L`-algebra with
  `Algebra.IsCentral L D`, `r > 0` even, and `σ : L →+* L` with `σ ω ≠ ω` for some `ω`. Let
  `τ` be an additive, anti-multiplicative, involutive map of `M_r(D)` with
  `τ (algebraMap L _ c) = algebraMap L _ (σ c)`. Then there is a unit `y` of `M_r(D)` with
  `τ y = y` and `y⁻¹ * τ (halfIdempotent r) * y = 1 - halfIdempotent r`.
- `exists_hyperbolic_twist`. The same over an `F`-algebra `B` with an `F`-algebra isomorphism
  `Φ : B ≃ M_r(D)` (`D` central over the field `F`, `r > 0` even) and a map `τ` of `B` with
  the same four properties: there are a unit `y` of `B` with `τ y = y`, an idempotent `e₀`
  with `y⁻¹ * τ e₀ * y = 1 - e₀`, and a unit `j` with `j * e₀ = (1 - e₀) * j`.
- `twistInvolution τ y hy`: for an involution `τ : FirstKindInvolution K B` of an algebra over
  a commutative ring and a unit `y` with `τ y = y` (hypothesis `hy`), the involution
  `b ↦ y⁻¹ * τ b * y`. Lemmas: `involution_inv_mul_eq_one` (`τ y⁻¹ * y = 1`),
  `twistInvolution_apply`, `twistInvolution_unit` (it fixes `y`), `mul_twistInvolution`
  (`τ b * y = y * twistInvolution τ y hy b`), and `twistInvolution_algebraMap` (if `τ` acts on
  the image of a commutative `E` by a map `c`, so does the twisted involution).
- `exists_hyperbolic_idempotent` (main result). Let `F` be a totally complex number field,
  `E/F` a separable quadratic extension, and `B` a finite-dimensional central simple
  `E`-algebra which is an `F`-algebra with `IsScalarTower F E B`. Let
  `τ : FirstKindInvolution F B` act on `E` by `conjugation F E`, let `y` be a unit with
  `τ y = y`, `e₀` an idempotent with `y⁻¹ * τ e₀ * y = 1 - e₀`, and `j` a unit with
  `j * e₀ = (1 - e₀) * j`. Suppose (`hnorm`) that for every finite place `v` at which
  `skewSq F E` is not a square in `F_v`, every `n`, every `F_v(√d)`-algebra isomorphism
  `f : F_v(√d) ⊗_E B ≃ M_n(F_v(√d))` and every invertible matrix `H` with `n` even,
  `ct H = H` and `f (nonsplitInvolution F E B F_v τ z) = H⁻¹ * ct (f z) * H` for all `z`,
  there is `b ∈ F_v(√d)` with `star b * b = (-1) ^ (n / 2) * det H`. Then there are an
  idempotent `e` of `B` with `τ e = 1 - e` and a unit `P` with `P * e = (1 - e) * P`.

## Proofs

**Antidiagonal matrix.** `revMatrix_mul_self` evaluates the sum defining an entry at its only
nonzero term `rev i`. For `revMatrix_mul_halfIdempotent` write `r = k + k`; the entry `(i, j)`
of both sides vanishes unless `j = rev i`, and then the two sides are `[rev i < k]` and
`[i ≥ k]`, which agree since `rev i = 2k - 1 - i`. The two `transpose_map` lemmas are entrywise,
using that `j.rev = i` if and only if `i.rev = j`.

**`exists_hyperbolic_twist_matrix`.** By `exists_hermitian_normalForm` (module
`Langlands.Algebra.CentralSimple.MatrixInvolutionNormalForm`), `τ X = G (X.map θ)ᵀ G⁻¹` for an
involution `θ` of `D` and a unit `G` with `(G.map θ)ᵀ = G`; additivity and `θ 1 = 1` give
`θ 0 = 0` and `θ 1 = 1`. Let `J = revMatrix r`, a unit with `J⁻¹ = J`, and `y = G J`. Then
`τ y = G (J.map θ)ᵀ (G.map θ)ᵀ G⁻¹ = G J G G⁻¹ = y` by `transpose_map_mul`, and
`y⁻¹ τ(e) y = J G⁻¹ G e G⁻¹ G J = J e J = halfComplement r = 1 - e` for `e = halfIdempotent r`.

**`exists_hyperbolic_twist`.** Transport `τ` to `τ' = Φ ∘ τ ∘ Φ⁻¹` on `M_r(D)` and apply the
matrix version. Take for `y` and `j` the images under `Φ⁻¹` of the unit given there and of
`revMatrix r`, and `e₀ = Φ⁻¹ (halfIdempotent r)`; the identities are those of the matrix case
and `revMatrix_mul_halfIdempotent`, transported by `Φ⁻¹`.

**`twistInvolution`.** Linearity is that of `τ`; `y⁻¹ τ(1) y = 1`;
`y⁻¹ τ(ab) y = (y⁻¹ τ(b) y)(y⁻¹ τ(a) y)` by inserting `y y⁻¹`; and the twist is involutive
because `y⁻¹ τ(y⁻¹ τ(b) y) y = (y⁻¹ y) b (τ(y⁻¹) y)` with `τ y = y` and
`τ(y⁻¹) y = τ(y⁻¹) τ(y) = τ(y y⁻¹) = 1`. For `twistInvolution_algebraMap`, the scalar
`algebraMap E B (c e)` commutes with `y⁻¹`.

**`exists_hyperbolic_idempotent`.** Let `τ₀ = twistInvolution τ y hy`, so that `τ₀` acts on `E`
by the conjugation, `τ₀ y = y`, `τ b * y = y * τ₀ b`, and `τ₀ e₀ = 1 - e₀`. At every place `v`,
`1 ⊗ y = x_v τ₀(x_v)` for a unit `x_v` of `F_v ⊗[F] B`: at infinite places by
`exists_eq_mul_baseChange_infinitePlace`, at finite places where `skewSq F E` is a square by
`exists_eq_mul_baseChange_of_isSquare`, and at the remaining finite places by
`exists_eq_mul_baseChange_nonsplit` applied to `τ₀`, `τ`, `e₀`, `j` and `hnorm`, with the local
field structure of `F_v` from the module `Langlands.Global.FiniteCompletionLocalField` and
`finiteCompletion_unitaryInvolutionSplitting`. Landherr's theorem `numberFieldLandherr` for `τ₀`
gives a unit `x` of `B` with `y = x τ₀(x)`, hence `y⁻¹ = τ₀(x⁻¹) x⁻¹`. Put `e = x e₀ x⁻¹` and
`P = x j x⁻¹`. Then `e` is idempotent and `P e = x (j e₀) x⁻¹ = x (1 - e₀) j x⁻¹ = (1 - e) P`.
Finally `τ b = y τ₀(b) y⁻¹`, so
`τ e = x τ₀(x) · τ₀(x⁻¹) (1 - e₀) τ₀(x) · τ₀(x⁻¹) x⁻¹ = x (1 - e₀) x⁻¹ = 1 - e`.
