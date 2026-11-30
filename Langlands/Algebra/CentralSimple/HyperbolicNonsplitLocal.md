# Symmetric units of the form `x τ(x)` at a nonsplit completion

Module: `Langlands.Algebra.CentralSimple.HyperbolicNonsplitLocal`.

This module solves `1 ⊗ y = x τ₀(x)` over a nonarchimedean local field `K` in which the
quadratic center does not split, for an involution `τ₀` that has a hyperbolic idempotent, a
`τ₀`-symmetric unit `y`, and the twisted involution `τ = Int(y) ∘ τ₀` acting on the center by
the conjugation. The extra input is that the signed Gram determinant of `τ` is a norm. It also
contains the matrix computations used: the diagonal half idempotent, its behaviour under
conjugate transposition and under the antidiagonal matrix, and the transport of these facts
through a congruence `ct(P) H P = J`.

Notation: `FirstKindInvolution F B` (module `Langlands.GroupScheme.Quaternionic.Involution`) is
the type of `F`-linear, anti-multiplicative and involutive maps of an `F`-algebra `B`, and
`τ.baseChange k` is `id_k ⊗ τ` on `k ⊗[F] B`. `Landherr.ct c X` is the conjugate transpose
`(X.map c)ᵀ` of a matrix over a field with ring endomorphism `c` (module
`Langlands.Algebra.CentralSimple.LandherrHermitianUnitary`). `maxWittGram L n` is the
antidiagonal `n × n` matrix with entries `1` at `(i, rev i)` and `0` elsewhere (module
`Langlands.Shimura.Unitary.FiniteModels`). For a quadratic extension `E/F` with
`d = skewSq F E` nonsquare in `K`, `nonsplitField F E K` is `K(√d)`, `nonsplitAlg F E B K` is
`K(√d) ⊗_E B`, `nonsplitEquiv F E B K : K ⊗_F B ≃ K(√d) ⊗_E B`, `nonsplitInvolution F E B K τ`
is the involution of `K(√d) ⊗_E B` corresponding to `τ_K`, and `nonsplitConjHom F E K` is the
conjugation of `K(√d)` over `K` (modules `Langlands.Algebra.CentralSimple.LandherrNonsplit` and
`Langlands.Algebra.CentralSimple.LandherrNonsplitLocal`).

## Statements

- `baseChange_mul_of_twist`. If `τ₀`, `τ` are involutions of the `F`-algebra `B` and
  `τ b * y = y * τ₀ b` for every `b`, then for every commutative `F`-algebra `k` and every
  `z ∈ k ⊗[F] B`, `τ.baseChange k z * (1 ⊗ y) = (1 ⊗ y) * τ₀.baseChange k z`.
- `halfIdempotent n` and `halfComplement n`: for a ring `L`, the diagonal matrices of `M_n(L)` with diagonal
  entry `1` at the indices `i < n / 2` (respectively `i ≥ n / 2`) and `0` elsewhere.
- `halfIdempotent_mul_self`: `halfIdempotent n` is idempotent.
  `one_sub_halfIdempotent`: `1 - halfIdempotent n = halfComplement n`.
- `ct_mul_matrix`, `ct_one_matrix`: `ct c (X * Y) = ct c Y * ct c X` and `ct c 1 = 1` for
  square matrices over a field `L` with a ring endomorphism `c`.
  `ct_halfIdempotent`: `ct c (halfIdempotent n) = halfIdempotent n`.
- `maxWittGram_mul_halfIdempotent`: for even `n`,
  `maxWittGram L n * halfIdempotent n = halfComplement n * maxWittGram L n`.
- `hyperbolic_conj_of_congruence`. Let `n` be even, `c` a ring endomorphism of the field `L`,
  and `P`, `H` invertible `n × n` matrices with `ct c P * H * P = maxWittGram L n`. Put
  `X = P * halfIdempotent n * P⁻¹` and `W = P * maxWittGram L n * P⁻¹`. Then `X * X = X`,
  `H⁻¹ * ct c X * H = 1 - X`, and `W * X = (1 - X) * W`.
- `exists_eq_mul_baseChange_nonsplit` (nonsplit places). Let `E/F` be a separable quadratic
  extension with `F` of characteristic zero, `B` a finite-dimensional central simple
  `E`-algebra which is an `F`-algebra with `IsScalarTower F E B`, and `K` a nonarchimedean
  local field over `F` with `UnitaryInvolutionSplitting K` in which `skewSq F E` has nonsquare
  image. Let `τ₀`, `τ` be involutions of the `F`-algebra `B` with
  `τ (algebraMap E B e) = algebraMap E B (conjugation F E e)`, let `y` be a unit of `B` with
  `τ₀ y = y` and `τ b * y = y * τ₀ b` for all `b`, let `e₀` be an idempotent with
  `τ₀ e₀ = 1 - e₀`, and let `j` be a unit with `j * e₀ = (1 - e₀) * j`. Suppose (`hnorm`)
  that for every `n`, every `K(√d)`-algebra isomorphism `f : K(√d) ⊗_E B ≃ M_n(K(√d))` and
  every invertible matrix `H` with `n` even, `ct H = H` and
  `f (nonsplitInvolution F E B K τ z) = H⁻¹ * ct (f z) * H` for all `z`, there is
  `b ∈ K(√d)` with `star b * b = (-1) ^ (n / 2) * det H`. Then there is a unit `x` of
  `K ⊗[F] B` with `1 ⊗ y = x * τ₀.baseChange K x`.

## Proofs

**`baseChange_mul_of_twist`.** Induction on the tensor `z`: on `a ⊗ b` both sides are
`a ⊗ (τ b * y)` and `a ⊗ (y * τ₀ b)`, equal by hypothesis; sums follow by additivity.

**Half idempotent.** `halfIdempotent_mul_self`, `one_sub_halfIdempotent` and
`ct_halfIdempotent` are entrywise computations on diagonal matrices with entries `0` and `1`,
which are fixed by `c`. `ct_mul_matrix` is `Matrix.map_mul` with `Matrix.transpose_mul`.
For `maxWittGram_mul_halfIdempotent`, write `n = k + k`; the entry `(i, j)` of both sides is
zero unless `j = rev i`, and then the two sides are `[rev i < k]` and `[i ≥ k]`, which agree
since `rev i = 2k - 1 - i`.

**`hyperbolic_conj_of_congruence`.** Write `p = P`, `J = maxWittGram L n`, `D` and `D'` for
the half idempotent and its complement. From `J * J = 1` (`maxWittGram_sq`) and the
congruence one gets `ct p * H = J * p⁻¹` and `H⁻¹ * ct(p⁻¹) = p * J`. Also
`p D' p⁻¹ = 1 - X`. Then `X * X = p (D D) p⁻¹ = X`;
`H⁻¹ ct(X) H = (H⁻¹ ct(p⁻¹)) D (ct p H) = p J D J p⁻¹ = p D' (J J) p⁻¹ = 1 - X`, using
`ct D = D` and `J D = D' J`; and `W X = p J D p⁻¹ = p D' J p⁻¹ = (1 - X) W`.

**`exists_eq_mul_baseChange_nonsplit`.** By `exists_nonsplit_chart` there are an isomorphism
`f : K(√d) ⊗_E B ≃ M_n(K(√d))` and an invertible Hermitian `H` with `f ∘ θ = H⁻¹ ct(f ·) H`
for `θ = nonsplitInvolution F E B K τ`. Composing `nonsplitEquiv` with `f` gives a ring
isomorphism `Ψ : K ⊗_F B ≃ M_n(K(√d))` with `Ψ (τ_K z) = H⁻¹ ct(Ψ z) H`, and composing further
with `Matrix.toLinAlgEquiv'` gives `Φ : K ⊗_F B ≃ End(K(√d)ⁿ)`.

The size `n` is even: `f₀ = 1 ⊗ e₀` is an idempotent and `1 ⊗ j` conjugates it to
`1 - f₀`, so `Φ f₀` has range and kernel of equal dimension
(`finrank_range_eq_finrank_ker`), whose sum is `n`.

By `hnorm` the signed determinant `(-1) ^ (n / 2) det H` is a norm `star b * b`, so
`exists_even_gram_congruence` (module `Langlands.Shimura.Unitary.LocalHermitianWitt`, applied
with the conjugation `nonsplitConjInvolution F E K`, whose matrix transpose agrees with `ct`
entrywise) gives an invertible `P` with `ct P * H * P = maxWittGram`. Let `X`, `W` be as in
`hyperbolic_conj_of_congruence` and `e' = Ψ⁻¹ X`. Then `e'` is an idempotent with
`τ_K e' = 1 - e'`, and the unit `Ψ⁻¹ W` conjugates `e'` to `1 - e'`. By
`exists_conj_of_conj_one_sub` (module `Langlands.Algebra.CentralSimple.HyperbolicLocalSolution`)
there is a unit `g` with `g f₀ = e' g`. Finally, by `baseChange_mul_of_twist`,
`(1 ⊗ y) τ₀_K(e') = τ_K(e') (1 ⊗ y) = (1 - e') (1 ⊗ y)`, and
`exists_eq_mul_involution_of_conj_idempotent` (same module), applied to `τ₀_K`, the symmetric
unit `1 ⊗ y`, the idempotent `f₀` with `τ₀_K f₀ = 1 - f₀`, the unit `g` and `e'`, gives the
unit `x` with `1 ⊗ y = x τ₀_K(x)`.
