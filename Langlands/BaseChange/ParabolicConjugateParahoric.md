# Parabolic elements with a conjugate in a parahoric coset of a power of `ζ`

`Langlands.BaseChange.ParabolicConjugateParahoric` proves
`parabolicConjugateParahoric : ParabolicConjugateParahoricStatement` (one universe `u`, the
universe of `F`). Its main consequence is Waldspurger's lemma IV 3 (ii). Suppose `e` and `d` are
coprime, `e s = n`, and some block size of `λ` is not divisible by `e`. Then the constant term
along the standard parabolic subgroup `P(λ)` of a function supported in `ζ^{sd} I_{α^e}`
vanishes, because no element of `P(λ)` has a conjugate in `ζ^{sd} I_{α^e}`. The module proves
this through determinants of the diagonal blocks.

## Setting

- `F` is a non-archimedean local field (`IsNonarchimedeanLocalField F`) with valuation ring
  `𝒪[F]`, `ϖ ∈ 𝒪[F]` is a uniformizer (`Irreducible ϖ`), and `ordOf hϖ : F → ℤ` is the
  normalized valuation (`c = ϖ^{ordOf c} w` with `w` a unit).
- `n = m + 1`. `λ = B` is a block shape of `n` (`GeneralLinear.BlockShape`, an ordered
  decomposition `n = λ_1 + ⋯ + λ_t`, `B.size i = λ_i`). `B.parabolic F ⊆ GL_n(F)` is the standard
  upper block parabolic subgroup `P(λ)`, and `B.leviProjection F : P(λ) → ∏_i GL_{λ_i}(F)` takes
  `p` to its diagonal blocks `p_i`.
- For `blk : Fin n → ℕ`, `J0 F blk` is the standard parahoric subgroup: invertible matrices `g`
  such that `g` and `g⁻¹` have integral entries, and the entries `(a, b)` with
  `blk b < blk a` lie in the maximal ideal. For `blk = 0` this is `GL_n(𝒪_F)`.
- `ζ = iwahoriRotation hϖ m` is Waldspurger's element of IV 1 that generates the normalizer of the
  Iwahori subgroup modulo the Iwahori subgroup; `ζ^{m+1} = ϖ` (`coe_iwahoriRotation_pow_card`).
- For a block shape `α` of `s` with `e s = m + 1`, `repeatShape α e (m + 1) hN` is Waldspurger's
  shape `α^e`, and `I_{α^e} = J0 F (blkOf α^e)`. The Library's
  `iwahoriRotation_pow_conj_mem_J0_repeatShape_iff` says that `ζ^s` normalizes `I_{α^e}`.
- `normalizedParabolicConstantTerm F B` and `kappaParabolicConstantTerm F B κ hκ` are the
  Library's normalized constant term and `κ`-weighted constant term along `P(λ)`. They send a
  Schwartz–Bruhat function `φ` on `GL_n(F)` to the function
  `δ_P(x)^{1/2} ∫_U ∫_K φ(k⁻¹ x u k) dk du` on the Levi subgroup, resp. to the same integral with
  the weight `κ(det k)`. Here `K = GL_n(𝒪_F)` and `U` is the unipotent radical of `P(λ)`.

## Statement

`ParabolicConjugateParahoricStatement` says that for every such `F`, `ϖ`, `m` and `λ`:

1. **Unit determinants.** If `p ∈ P(λ)`, `g ∈ GL_n(F)` and `g⁻¹ p g ∈ J0 F blk` for some `blk`,
   then `ordOf (det p_i) = 0` for every block `i`.
2. **Rotation cosets.** For a block shape `α` of `s`, `e s = n` and `d ∈ ℤ`: if `p ∈ P(λ)`,
   `g ∈ GL_n(F)` and `(ζ^{sd})⁻¹ g⁻¹ p g ∈ I_{α^e}`, then `e · ordOf (det p_i) = d · λ_i` for
   every block `i`.
3. **No conjugates in the coset.** If moreover `d` and `e` are coprime (`IsCoprime d e`) and some
   `λ_i` is not divisible by `e`, then `(ζ^{sd})⁻¹ g⁻¹ p g ∉ I_{α^e}` for all `p ∈ P(λ)` and
   `g ∈ GL_n(F)`.
4. **Vanishing of constant terms.** Under the hypotheses of 3, let `φ` be a Schwartz–Bruhat
   function on `GL_n(F)` that vanishes outside `ζ^{sd} I_{α^e}` (`φ y ≠ 0` implies
   `(ζ^{sd})⁻¹ y ∈ I_{α^e}`). Its normalized constant term vanishes at every point of the Levi
   subgroup, and so does its `κ`-weighted constant term for every continuous character
   `κ : F^× → 𝕋`. Part 4 is stated for every Borel measurable structure on `GL_n(F)`.

The parts are also separate theorems: `ordOf_det_leviProjection_eq_zero`,
`ordOf_det_leviProjection_of_mem_rotationCoset`, `not_mem_rotationCoset`,
`normalizedParabolicConstantTerm_eq_zero` and `kappaParabolicConstantTerm_eq_zero`.

## Proof

**Block triangular characteristic polynomials.** For a matrix `M` that is block triangular for
`b : ι → β` (`Matrix.BlockTriangular`, `β` finite and linearly ordered), the characteristic
matrix is block triangular too. Its diagonal blocks are the characteristic matrices of the
diagonal blocks of `M`, so Mathlib's `BlockTriangular.det_fintype` gives
`charpoly M = ∏_k charpoly (M.toSquareBlock b k)` (`charpoly_eq_prod_of_blockTriangular`).

**Part 1.** Let `X = g⁻¹ p g ∈ J0 F blk`. Then `X` and `X⁻¹` have integral entries. Written in
block coordinates (`B.indexEquiv`), `p` is block upper triangular by `mem_parabolic_iff`, and its
diagonal blocks are reindexings of the blocks `p_i` given by `leviProjection`. So
`charpoly p = ∏_i charpoly p_i`, and the same factorization holds for determinants.

Since `charpoly p = charpoly X` is the image of the monic characteristic polynomial of an
integral matrix, Gauss's lemma (`IsIntegrallyClosed.eq_map_mul_C_of_dvd`) shows that each monic
factor `charpoly p_i` has integral coefficients (`coeff_zero_mem_integer_of_dvd_charpoly`). Hence
`det p_i = ± (charpoly p_i)(0)` is integral and `ordOf (det p_i) ≥ 0`. The determinants of `X`
and `X⁻¹` are integral (`det_mem_integer`) with product `1`, so `ordOf (det X) = 0`. Since
`det X = det p = ∏_i det p_i`, the nonnegative integers `ordOf (det p_i)` sum to `0`. So each of
them is `0`.

**Part 2.** Put `x = g⁻¹ p g` and `y = ζ^{sd} = (ζ^s)^d`. Since `ζ^s` normalizes `I_{α^e}`, so
does `y`. Induction on `k` gives `(y^k)⁻¹ x^k ∈ I_{α^e}`, because
`(y^{k+1})⁻¹ x^{k+1} = (y⁻¹ ((y^k)⁻¹ x^k) y)(y⁻¹ x)`. From `s e = m + 1` and `ζ^{m+1} = ϖ` we
get `y^e = ζ^{(m+1)d}`, the scalar matrix `ϖ^d` (`iwahoriRotation_pow_card_eq_scalar`). Scalar
matrices lie in `P(λ)` (`scalar_mem_parabolic`) and are central (`scalar_mul_comm`). So
`q = ϖ^{-d} p^e` lies in `P(λ)`, and
`g⁻¹ q g = (y^e)⁻¹ x^e ∈ I_{α^e}`. Part 1 gives `ordOf (det q_i) = 0`. Since `leviProjection` is
a homomorphism, `q_i = ϖ^{-d} p_i^e` and
`det q_i = ϖ^{-dλ_i} (det p_i)^e` (`det_leviProjection_scalar`). Therefore
`e · ordOf (det p_i) = d λ_i`.

**Part 3.** By part 2, `e` divides `d λ_i`; since `d` and `e` are coprime, `e` divides `λ_i` for
every `i`.

**Part 4.** For a point `x` of the Levi subgroup, `u` in the unipotent radical and `k ∈ K`, the
element `x u` lies in `P(λ)`. By part 3 with `g = k`, `φ(k⁻¹ x u k) = 0`
(`apply_conj_leviEmbedding_mul_eq_zero`). The evaluation formulas
`normalizedParabolicConstantTerm_apply` and `kappaParabolicConstantTerm_apply` then show that both
constant terms are integrals of the zero function.

## Relation to the source

Waldspurger (IV 1) takes `d, e ∈ ℤ` with `e ≥ 1` and `e | n`, and `α ∈ 𝒫(n/e)`. He defines
`f^{d,e}_α` as the characteristic function of `ζ^{nd/e} I_{α^e}` divided by `mes(I_{α^e})`, and
notes that `ζ^{n/e}` normalizes `I_{α^e}`. With `s = n/e` this function is supported in
`ζ^{sd} I_{α^e}`.

Lemma IV 3 assumes `gcd(d, e) = 1` and `λ ∈ 𝒫(n)`. Part (ii) states that if there is no
`μ ∈ 𝒫(n/e)` with `λ = eμ`, then `(f^{d,e}_α)^P = 0`. A `μ` with `λ = eμ` exists exactly when
`e` divides every `λ_i`, so the hypothesis of (ii) is the hypothesis `∃ i, ¬ e ∣ λ_i` of parts 3
and 4. The constant term in the proofs of IV 3 and IV 4 is
`f^P(ℓ) = δ_P(ℓ)^{1/2} ∫ f(k⁻¹ ℓ u k) du dk` over `U × K`. Its vanishing does not depend on the
normalization of the measures. Part 4 is therefore lemma IV 3 (ii) for the Library's normalized
constant term, and also for its `κ`-weighted constant term. It holds for every Schwartz–Bruhat
function supported in `ζ^{sd} I_{α^e}`.

The proofs differ. Waldspurger decomposes `K = ⋃_{w ∈ W'} (K ∩ U) K_L w I_β`, with `β = α^e`.
He then shows by a lattice computation that each contribution `f_w` vanishes. If
`w⁻¹ ℓ u w ∈ ζ^{nd/e} I_β`, then each diagonal block `ℓ_j` maps the lattices `L_i ∩ V_j`
of the chain attached to `w` onto `L_{i + d t(α)} ∩ V_j`, where `t(α)` is the number of blocks
of `α` (conditions (2)–(4) of the proof). Comparing indices of consecutive lattices and using
`gcd(d, e) = 1` then forces `e | λ_j`. The Lean proof replaces the lattice computation and the
decomposition of `K` by the determinant argument above. It applies to conjugation by any
`g ∈ GL_n(F)`, not only by elements of `K`.

## Source

- J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
  fondamental*, Canad. J. Math. 43 (1991), 852–896, <https://doi.org/10.4153/CJM-1991-049-5>:
  IV 1 (the element `ζ`, the functions `f^{d,e}_α` and the normalization of `I_{α^e}` by
  `ζ^{n/e}`, printed p. 862), lemma IV 3 (ii) and its proof (printed pp. 863–865), and the
  constant term formula in the proof of IV 4 (printed p. 866).
