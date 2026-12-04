# A strictly contracting side of a reducible two-block induction on a cover

Module `Langlands.Covering.KazhdanPatterson.CoverTwoBlockStrictConstituent`.

Let `σ` be a central two-cocycle on `GL_{s+1}(F)` with values in the `n`-th roots of unity, over a nonarchimedean local field with `(n : F) ≠ 0`. Let `D` be an open local splitting, which gives the extension `σ.Extension` its topology, and let `ϖ ∈ Fˣ`. For simple roots `a, b : Fin s`, the notation `M̃_I`, `I = univ.erase a`, `M̃_J`, `J = univ.erase b`, and `z_b = kpFundamentalCentral σ ϖ b` is as in `CoverTwoBlockJacquetValues`. Write `i(ρ)` for the induction `kpLeviInduction σ D hn (Finset.subset_univ I)` of a representation `ρ` of `M̃_I` to the covered Levi `M̃_univ` of all simple roots, which is the whole cover. Write `r_b` for the Jacquet functor `kpLeviJacquet σ D hn (Finset.subset_univ J)` from `M̃_univ` to `M̃_J`.

Let `α` be real exponents on the two blocks, and let `χ_α = coveredLeviBlockRealPowerCharacter (maximalShape a) σ α` be the character `x ↦ ∏ i, |det x_i| ^ α i` of `M̃_I`. Put `α₁ = α (maximalShapeFirst a)`, `α₂ = α (maximalShapeSecond a)`, and `N = |ϖ ^ n|`.

The element `ϖ` is arbitrary in the setup, but the results restrict it. `exists_jacquet_piece_values` assumes `ϖ ^ n ≠ 1`. `exists_strict_side` assumes `ϖ ^ n ≠ 1` and `0 < N < 1`. The strict bound `N < 1` is essential there, even with `ϖ ^ n ≠ 1`. Here is an example.
- Take the degree-one cover of `GL₂(ℚ₃)`: `s = 1`, `a = b = 0`, `n = 1`, and `M̃_I` is the diagonal torus.
- Take `ϖ = −1`, `ρ = δ_B^{−1/2}` with `δ_B(diag(x, y)) = |x / y|`, and `α = (1/2, −1/2)`.
- Then `ρ` is irreducible and cuspidal, `ρ ⊗ χ_α` is trivial, `(a + 1) α₁ + (s − a) α₂ = 0`, `α₁ ≠ 0`, `ϖ ^ n = −1 ≠ 1` and `0 < N`. But `N = 1`.
- The induction `i(ρ)` is the unnormalized induction of the trivial character and contains the constants `Y₁`. Put `Y₂ = i(ρ) / Y₁`.
- The normalized Jacquet module of `i(ρ)` has two one-dimensional geometric-lemma pieces, and that of `Y₁` is one-dimensional. By exactness, `r_0 Y₂` is one-dimensional as well.
- The torus acts on all these pieces by characters that are products of powers of `|x|` and `|y|`. So `z_0`, which lies over `diag(−1, 1)`, acts by `1` on `r_0 Y₁` and on `r_0 Y₂`, and neither side is strictly contracting.

The hypothesis `α₁ ≠ 0` of `exists_strict_side` separates the two types of scalars (it gives `E_A ≠ 1`). Without it, the scalars of norm at least one need not sit at a single piece. On the same group take `ϖ = 3`, so `N = 1/3`, the trivial character `ρ` of the diagonal torus and `α = (0, 0)`. Then `(a + 1) α₁ + (s − a) α₂ = 0`, and the Jacquet module `r_0 i(ρ)` has two full pieces, of the identity and of the swap, on both of which `z_0` acts by `1`. (This `i(ρ)` is irreducible, so the conclusion of `exists_strict_side` still holds there, trivially.)

## Declarations

- `kpFundamentalCentralLevi σ ϖ b` is `z_b` as an element of `M̃_J`, and `kpFundamentalCentralLevi_comm` states that it commutes with `M̃_J`.
- `conjugate_piece_action`: on a representation of `M̃_J` isomorphic to the conjugate `ᵍρ` (`Aubert.General.conjugationFunctor`) of a representation `ρ` of `M̃_I` with central character `ω`, the element `z_b` acts by the scalar `ω (g⁻¹ z_b g)`.
- `exists_jacquet_piece_values`, **the pieces of the Jacquet module along `b`**: let `ϖ ^ n ≠ 1`, let `ρ` be irreducible and cuspidal (`IsKPStandardCuspidal`) with central character `ω`, and suppose that its twist by `χ_α` has a unitary central character. Suppose further that `E_A = (N ^ (a + 1)) ^ α₁` and `E_B = (N ^ (s - a)) ^ α₂` differ. (This already excludes `ϖ ^ n = 1`, which would give `E_A = E_B = 1`.) Then `r_b i(ρ)` has a filtration `fs` with scalars `d j` by which `z_b` acts on the pieces, and:
  - a piece with `d j ≠ 0` is irreducible;
  - each such `d j` satisfies either `b = a` and `‖d j‖ * E_A = 1`, or `b + 1 = s - a` and `‖d j‖ * E_B = 1`;
  - two pieces with nonzero scalars of the same norm are the same piece;
  - a piece with `d j = 0` is zero.
- `rpow_pow_mul_rpow_pow_eq_one`, `rpow_pow_ne_one` and `bad_alternative` are real inequalities. Under `k₁ x₁ + k₂ x₂ = 0`, the numbers `(N ^ k₁) ^ x₁` and `(N ^ k₂) ^ x₂` are mutually inverse. For `0 < N < 1`, `k > 0` and `x ≠ 0`, `(N ^ k) ^ x ≠ 1`. A scalar of norm at least one can then only be of the type whose number `E` is less than one.
- `exists_eq_of_eigen_prod`: an eigenvalue of `z` on a representation annihilated by `∏ j, (X - d j)` evaluated at `z` is one of the `d j`.
- `eigen_strict_side`, **choice of a strictly contracting side, abstractly**: for each index `b`, a central element `z b` acts by scalars `d b j` on the pieces of a filtration of `A b`. Suppose that the scalars of norm at least one all occur at a single index, at a single piece there, and that this piece is irreducible. Let `f b : R₁ b → A b` be injective and `g b : A b → R₂ b` surjective with `g b ∘ f b = 0`. Then either every eigenvalue of every `z b` on every `R₁ b` has norm less than one, or the same holds on every `R₂ b`.
- `exists_strict_side`, **a strictly contracting side**: let `ρ` be an irreducible cuspidal representation of `M̃_I` with central character `ω`, and suppose that its twist by `χ_α` has a unitary central character. Assume the normalization `(a + 1) α₁ + (s - a) α₂ = 0`, `α₁ ≠ 0`, `ϖ ^ n ≠ 1` and `0 < N < 1`. Let `Y₁ ↪ i(ρ) ↠ Y₂` be a short exact sequence of representations of `M̃_univ`. Then either all eigenvalues of all `z_b` on all `r_b Y₁` have norm less than one, or the same holds on all `r_b Y₂`.

## Proofs

`conjugate_piece_action` transports the action of `z_b` along the isomorphism. On `ᵍρ`, `z_b` acts as `ρ (g⁻¹ z_b g)`, and `g⁻¹ z_b g` is central in `M̃_I` (`conj_kpFundamentalCentral_mem_center`).

For `exists_jacquet_piece_values`, the published geometric lemma `kpLeviCuspidalGeometricLemma` (with `K = univ`) gives a filtration of `r_b i(ρ)`. Its full pieces are isomorphic to conjugates `ᵍʲρ`, where `g j` projects to a permutation matrix and conjugates `M̃_J` onto `M̃_I`, and distinct full pieces have conjugating elements in distinct cosets of `M̃_I`. Its other pieces are zero, because `I` and `J` have the same number of simple roots. Put `d j = ω (g_j⁻¹ z_b g_j)` on the full pieces and `0` on the others. Then:
- the full pieces are irreducible, since conjugation preserves irreducibility;
- `norm_centralCharacter_conj_kpFundamentalCentral` gives the norms `‖d j‖` of their scalars, with the two types `‖d j‖ * E_A = 1` and `‖d j‖ * E_B = 1`;
- two full pieces with scalars of the same norm are of the same type, because `E_A ≠ E_B`. `inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal` then puts `g_j⁻¹ g_j'` in `M̃_I`, so the two pieces coincide.

For `eigen_strict_side`, suppose that `R₁ b₁` has an eigenvector of `z b₁` with eigenvalue `e₁` of norm at least one, and `R₂ b₂` one with eigenvalue `e₂`. The polynomial `∏ j, (X - d b j)` kills `z b` on `A b` (`CentralEigenspaceSplitting.aeval_prod_eq_zero`), hence on its subrepresentations and quotients. So `e₁` and `e₂` are scalars of pieces, and the hypotheses force the same index and the same irreducible piece. `CentralEigenspaceSplitting.not_eigenvalue_sub_and_quotient` excludes that a subrepresentation and the corresponding quotient both have this eigenvalue, since the piece is irreducible and its eigenvalue differs from those of the other pieces.

For `exists_strict_side`, the normalization `(a + 1) α₁ + (s - a) α₂ = 0` gives `E_A * E_B = 1`, and `α₁ ≠ 0` with `0 < N < 1` gives `E_A ≠ 1`, hence `E_A ≠ E_B`. A scalar of norm at least one has type `A` with `b = a` when `E_A < 1`, and type `B` with `b + 1 = s - a` when `E_A > 1`. In both cases the bad scalars occur at a single index `b`, and the uniqueness clause of `exists_jacquet_piece_values` puts them at a single piece. The Jacquet functors are exact (`kpLeviJacquet_mapsShortExactIntertwiners`), so `eigen_strict_side` applies to the images of `Y₁ ↪ i(ρ) ↠ Y₂`.

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), proof of Theorem VII.1.3, printed pp. 224–226. There the central character of `ρ` on the split component `A_M` is either unitary or strictly expanding or contracting on `A_M^{++}`, and Casselman's criterion applies to the constituent whose Jacquet modules carry only the contracting exponent. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10, printed p. 1081, apply Renard's VII.1.3 to the covers of `GL_r`.

The module follows Renard's choice of the contracting constituent. On the cover, the central fundamental elements replace `A_M`, and the choice is made by the eigenvalues on the pieces of the geometric-lemma filtration, without first determining the Jacquet modules of the two constituents.
