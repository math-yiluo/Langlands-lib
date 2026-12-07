# Representation-theoretic inputs for composing archimedean presentations

Let `F` be an `RCLike` field, so the archimedean cases are `ℝ` and `ℂ`. Write
`N = n₁ + ⋯ + n_m` for a block shape `B`, `M` for its block Levi
`GL_{n₁}(F) × ⋯ × GL_{n_m}(F)`, `P = M U_B` for its standard upper block parabolic, and
`K` for `O(N)` or `U(N)` (the Library's `unitaryCompact F N`). Blocks, block inductions
`I(π, s)`, their `(𝔤, K)`-modules, compact pictures and meromorphic presentations are those of
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`.

This module states four propositions and proves none of them. The first three are statements
about blocks and block inductions alone. The fourth says that they, with the integrability of
majorants `IntertwiningMajorantIntegrabilityFor F`, give the composition property
`UnnormalizedPresentationCompositionFor F` of the module `UnnormalizedExistenceInputs`.
Each statement has a version over a general `F` and a conjunction over `ℝ` and `ℂ`.

## Uniform moderate growth

`BlockUniformModerateGrowthFor F` asks, for every irreducible admissible block `b` of
`GL_n(F)`, for one natural number `r` such that every `K`-finite function `v` of `b` satisfies

```text
|v(g)| ≤ C_v ‖g‖_H^r        for all g ∈ GL_n(F),
```

with a constant `C_v` that may depend on `v`. Here `‖g‖_H = max(1, ‖g‖, ‖g⁻¹‖)` is the
Library's `unitHeight`, and `‖·‖` is the matrix norm of the scoped instance
`Matrix.Norms.Operator`: the operator norm for the sup norm on `F^n`, that is the maximum over
the rows of the sum of the absolute values of the entries. This norm is not invariant under
`K`, but `‖g h‖_H ≤ ‖g‖_H ‖h‖_H` (`unitHeight_mul_le`), so changing `g` by an element of a
fixed compact set changes `‖g‖_H` by at most a bounded factor. A block (`Block`) only asks that
each of its functions have moderate growth with its own exponent; the statement asks for one
exponent for the whole `(𝔤, K)`-module.

Mathematical origin. This is the uniform moderate growth of the `K`-finite vectors of an
irreducible Harish-Chandra module realized in functions of moderate growth, a part of
Harish-Chandra's theory of `K`-finite, `Z(𝔤)`-finite functions (N. Wallach, *Real Reductive
Groups I*, 1988, §2.A.2.1 for the height and §3.4.9 for the elliptic operator). For a block
it follows from the following argument.

1. Fix a nonzero `K`-finite function `v₀` of `b`, with exponent `r` given by the moderate
   growth of the block. Its `K`-span `W` is finite dimensional and spanned by finitely many
   right translates `v₀(· k_j)`. Since `‖g k‖_H ≤ c_K ‖g‖_H` with `c_K = max_{k ∈ K} ‖k‖_H`,
   every function of `W` satisfies a bound `C ‖g‖_H^r` with the same exponent `r`.
2. Let `B(X, Y) = Re tr(X Y)` on `𝔤 = 𝔤𝔩_n(F)`, choose a basis `Y_j` of `𝔨` (skew-hermitian
   matrices) and a basis `Z_l` of `𝔭` (hermitian matrices), both orthonormal for the positive
   definite form `Re tr(X Y*)`. The Casimir element of `B` is
   `Ω = ∑_l Z_l² − ∑_j Y_j²`, and the operator
   `Δ = ∑_l Z_l² + ∑_j Y_j² = Ω + 2 ∑_j Y_j²`, acting by right derivatives, is elliptic: its
   symbol at a covector `ξ` is `∑ ξ(X)²` over the orthonormal basis, nonzero for `ξ ≠ 0`.
3. `Ω` is central in the enveloping algebra and acts on the irreducible admissible module by a
   scalar (Schur's lemma for irreducible admissible `(𝔤, K)`-modules). The positive compact
   square sum `∑_j Y_j²` maps `W` into itself, since `W` is finite dimensional and stable
   under `K`. So `Δ` maps `W` into itself and a monic polynomial `p` (the minimal polynomial
   of `Δ` on `W`) satisfies `p(Δ) φ = 0` for every `φ ∈ W`. The operator `p(Δ)` is elliptic of
   order `2 deg p`, with symbol `(∑ ξ(X)²)^{deg p}` in top degree.
4. The Library's `lieGroupEllipticInteriorEstimate` gives, for each word `Q` in the basis, a
   compact set `V` and a constant `C` with `|(Q φ)(1)| ≤ C sup_V |φ|` for all smooth `φ`
   annihilated by `p(Δ)`. Left translates `x ↦ φ(g x)` of `φ ∈ W` are again annihilated,
   since right derivatives commute with left translation, so
   `|(Q φ)(g)| ≤ C sup_{x ∈ V} |φ(g x)| ≤ C C_φ ‖g‖_H^r max_V ‖·‖_H^r`. Every word derivative
   of every function of `W` has exponent `r`.
5. The span of the word derivatives of the functions of `W` is stable under `𝔤` and, as
   `k · (X φ) = (Ad(k) X)(k · φ)`, under `K`. By irreducibility it is the whole space of
   `K`-finite functions of `b`, which therefore all have exponent `r`.

## Independence of the compact picture from the parameter

`CompactPictureParameterIndependenceFor F` says that for every block shape `B`, every family of
blocks `π` and all `s, t ∈ ℂ^m`, the ranges of the compact pictures

```text
compactRestriction : I(π, s)_K → (K → M → ℂ),   f ↦ (k ↦ (m ↦ χ_s(m)⁻¹ f(m k)))
```

of the `K`-finite functions of `I(π, s)` and of `I(π, t)` agree, where
`χ_s(m) = ∏_i |det m_i|_F^{s_i + ρ_i}` is the Library's `inducingCharacter`.

Mathematical origin. This is the flat-section construction behind the compact picture of a
family of induced representations (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, 1989,
§I.1, which twists each block by its own power of the determinant; J. Arthur, *Intertwining
operators and residues I*, 1989, §1, for the parameter-independent compact model). For each
block index `i` the function `Λ_i(m u k) = |det m_i|_F` on `GL_N(F) = P K` is well defined,
since `|det|_F` is trivial on the compact group `M ∩ K`. It is smooth, positive and right
`K`-invariant: if `R_i(g)` denotes the rows of `g = m u k` in the blocks `i, i+1, …, m`, then
`R_i(g) R_i(g)* = D_i D_i*` for the block upper triangular matrix `D_i` with diagonal blocks
`m_i, …, m_m`, so the square of the usual absolute value of `det m_i` is the ratio of the Gram
determinants `det(R_i(g) R_i(g)*) / det(R_{i+1}(g) R_{i+1}(g)*)`. Put

```text
Λ^{t-s}(g) = ∏_i Λ_i(g)^{t_i - s_i},   so   Λ^{t-s}(m u g) = (χ_t(m) / χ_s(m)) Λ^{t-s}(g),
```

because `χ_t(m) / χ_s(m) = ∏_i |det m_i|_F^{t_i - s_i}`. Multiplication by `Λ^{t-s}` maps the
`K`-finite functions of `I(π, s)` to those of `I(π, t)` without changing their compact
pictures. Indeed, for `f` in `I(π, s)` the normalized slice of `Λ^{t-s} f` for the parameter
`t` at `k ∈ K` is `m ↦ χ_t(m)⁻¹ Λ^{t-s}(m k) f(m k) = χ_s(m)⁻¹ f(m k)`, the normalized slice of
`f` for `s`, since `Λ^{t-s}(k) = 1`. Right derivatives commute with left translations, so every
iterated right derivative `λ` of `Λ^{t-s}` (including `Λ^{t-s}` itself) has the same left
covariance `λ(m u g) = (χ_t(m)/χ_s(m)) λ(g)`, and the normalized slice of `λ h` for `t` at any
`g` is the constant `λ(g)` times the normalized slice of `h` for `s` at `g`. By the Leibniz
rule every iterated right derivative of `Λ^{t-s} f` is a sum of such products with `h` an
iterated right derivative of `f`, so its slices stay in `π_1 ⊗ ⋯ ⊗ π_m`, and it is again
invariant under left translation by the unipotent radical. Right `K`-invariance of `Λ^{t-s}` makes multiplication
commute with right translation by `K`, so `K`-finiteness is kept, and multiplication by
`Λ^{s-t}` is the inverse map.

## Admissibility of block inductions

`InducedAdmissibilityFor F` says that if every block `π_i` has an admissible `(𝔤, K)`-module,
in the sense of the Library's `IsAdmissibleGKModule` (every space of `K`-maps from a continuous
finite-dimensional representation of `K` into the module is finite dimensional), then so does
`I(π, s)` for every `s ∈ ℂ^m`.

Mathematical origin. This is the admissibility of parabolically induced Harish-Chandra modules,
proved through compact Frobenius reciprocity (N. Wallach, *Real Reductive Groups I*, 1988,
§§5.2.1–5.2.2, in the Hilbert model). For a block induction let `T : ℂ^d → I(π, s)_K` be a
`K`-map for a continuous representation `τ` of `K`, and let `S x = slice B s (T x) 1`, the
function `m ↦ χ_s(m)⁻¹ (T x)(m)` on the Levi, which lies in `π_1 ⊗ ⋯ ⊗ π_m` (the Library's
`leviProduct π`). The map `S` determines `T`: since `M` normalizes the unipotent radical and
`T(τ(k) x)` is the right translate of `T x` by `k`,
`(T x)(m u k) = (T x)(m k) = χ_s(m) (S(τ(k) x))(m)`. Since `χ_s` is trivial on `M ∩ K`, the map
`S` intertwines `τ` restricted to `M ∩ K = K_1 × ⋯ × K_m` with right translation of functions
on the Levi. Its image `V` is finite dimensional and lies in the span of finitely many products
`∏_i v_i(m_i)`. Fixing all coordinates but the `i`-th sends a function of `V` to a function of
the space of `π_i`; these partial evaluations span a finite-dimensional space `U_i`, stable
under `K_i`, hence made of `K_i`-finite functions. Partial evaluation commutes with right
translation by `K_i`, so the `K_i`-types of `U_i` occur in the restriction of `τ` to `K_i`.
Hence `U_i` lies in the sum `E_i` of finitely many `K_i`-isotypic parts of the `K_i`-finite
functions of `π_i`, which is finite dimensional by the admissibility of `π_i` and depends only
on `τ`. A function in the span of products whose partial evaluations lie in the `E_i` lies in
the span of the products of functions of the `E_i`, so `T ↦ S` embeds the space of `K`-maps
into the finite-dimensional space of linear maps `ℂ^d → E_1 ⊗ ⋯ ⊗ E_m`.

## The reduction

`UnnormalizedPresentationCompositionReductionFor F` (for `F` with its Borel σ-algebra) says
that `BlockUniformModerateGrowthFor F`, `CompactPictureParameterIndependenceFor F`,
`InducedAdmissibilityFor F` and `IntertwiningMajorantIntegrabilityFor F` together imply
`UnnormalizedPresentationCompositionFor F`; `UnnormalizedPresentationCompositionReduction` is
the conjunction over `ℝ` and `ℂ`.

Mathematical origin. For a length-additive product `σ₁ σ₂` the intertwining integral of
`M(σ₁ σ₂, π, s)` is the composite of those of `M(σ₂, π, s)` and `M(σ₁, σ₂π, σ₂ s)`
(J. Arthur, *Intertwining operators and residues I*, 1989, §1, (J2), for the unnormalized
operators; Mœglin–Waldspurger 1989, §I.1, for the normalized cocycle), by the factorization
`w_{σ₁σ₂} = w_{σ₁} w_{σ₂}` of Weyl representatives, the measure-preserving factorization of
the unipotent radical `N_{σ₁σ₂}` and Fubini's theorem. The three inputs enter as follows.

- One convergence threshold must serve every `K`-finite function `f` of `I(π, s)`. The
  threshold of `IntertwiningMajorantIntegrabilityFor F` depends on the growth exponent of the
  majorant `|f|`. The normalized slices of `f` are sums of products of `K`-finite functions
  of the blocks, so `BlockUniformModerateGrowthFor F` gives one exponent for all `f`.
- The chart numerator of a presentation must be entire in the parameter at every input of
  the compact chart, while the presentation constrains it only on the range of the compact
  restriction. By `CompactPictureParameterIndependenceFor F` this range `R` is the same for
  all parameters. The composite chart numerator at `t` first applies a fixed linear projection
  `p` of the compact chart onto `R`, then the chart numerator of `M(σ₂, π, ·)` at `t`, then
  that of `M(σ₁, σ₂π, ·)` at `σ₂ t`. For an input `φ`, `p φ` is the compact picture of a
  `K`-finite function `f₀` of `I(π, 0)`, whose `K`-span is a finite-dimensional
  representation of `K`. Its transport to `I(π, t)` by the flat sections, followed by the
  numerator of `M(σ₂, π, t)`, is a `K`-map from this fixed representation into
  `I(σ₂π, σ₂ t)`, and moving its values back to the parameter `0` gives a `K`-map into
  `I(σ₂π, 0)`. By `InducedAdmissibilityFor F` and the admissibility of the blocks these
  `K`-maps form a finite-dimensional space, so the output of the second step lies, for all
  `t`, in one finite-dimensional space of compact pictures. Expanding it in a basis whose
  coefficients are evaluations at finitely many points of `K × M` gives entire coefficients,
  and holomorphy of the composite follows coordinate by coordinate.
