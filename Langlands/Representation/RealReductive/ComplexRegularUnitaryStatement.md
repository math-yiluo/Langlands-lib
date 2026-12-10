# Unitary representations of `GL_n(ℂ)` with a regular integral infinitesimal character

Module `Langlands.Representation.RealReductive.ComplexRegularUnitaryStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`ComplexRegularUnitaryStatement n`, and does not prove it. It is the item S11.2 of the design
note `notes/representation/real-reductive-groups-design.md` (WP11). It uses the vocabulary of
the module `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` (namespace
`Langlands.Shimura.ClozelRealPlace`): `MatrixAlgebra n = Unit → M_n(ℂ)`,
`ComplexGroup n = GL_n(ℂ)` its group of units; `ComplexGroupRepresentation n`, a unitary
topologically irreducible representation of `GL_n(ℂ)` on a Hilbert space together with the
action `lie` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` on its `U(n)`-finite vectors obtained by differentiating
along curves (the real Lie algebra `𝔤𝔩_n(ℂ)` enters through `X ↦ (X, X̄)`, the first factor
holomorphic); `HasInfinitesimalCharacterOfWeight π wt`, which says that the centre of the
enveloping algebra of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` acts through `π` by the scalars by which it acts on
the irreducible finite-dimensional representation of highest weight `wt` (upper triangular
Borel subalgebra in both factors); and `baseChangeWeight κ = (-w₀κ, κ)`, the weight
`k ↦ -κ(n - 1 - k)` on the holomorphic factor and `κ` on the antiholomorphic factor.

## Statement

Let `κ : Fin n → ℤ` be strictly decreasing and `wt = baseChangeWeight κ`.

1. **Existence.** Some `P : ComplexGroupRepresentation n` has the infinitesimal character of
   highest weight `wt`.
2. **Uniqueness.** For any two such `P`, `P'` there is a unitary isomorphism
   `U : P.Space ≃ₗᵢ[ℂ] P'.Space` with `U (P(g) x) = P'(g) (U x)` for all `g` and `x`.
3. **Stability under the involutions.** Let `J` be a Hermitian matrix (`star J = J`) such that
   `σ(X) = J X* J` is an involution `σ : AlgebraInvolution ℝ (MatrixAlgebra n)`, and
   `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`). For every such `P` there is a unitary
   `U : P.Space ≃ₗᵢ[ℂ] P.Space` with `U (P(g) x) = P(θ g) (U x)`: `P ∘ θ` is unitarily
   equivalent to `P`.

Since `σ` is an involution, `J² = 1` (`σ²(X) = J² X J²` for all `X`, so `J²` is a positive
scalar whose square is `1`), `J` is unitary and `θ(k) = J k J` preserves `U(n)`. The
involutions `θ_{p,q}` of Clozel's descent are those with `J = diag(1, …, 1, -1, …, -1)`;
`compactInvolution n` (`J = 1`) and `noncompactInvolution n` are two of them.

The proposition does not state that the representation of (1) is tempered, nor that it is
unitarily induced from a unitary character of the diagonal torus. The derivation below shows
both, and the design note's S11.2 entry records them as a description of `π_κ` outside the
proposition. The uses below need only (1)–(3). The twisted trace argument for
`HasTwistedTracesOfWeight` identifies a unitary `Π` with this infinitesimal character with
`π_κ` through (2). The value of the twisted Euler–Poincaré number
(`TwistedEulerPoincareValueStatement`) is stated for every unitary irreducible
representation, and it vanishes off the infinitesimal character of `wt`. So no step
excludes non-tempered representations through temperedness.

The hypothesis that `κ` is strictly decreasing is needed. For `n = 2` and `κ = 0` the
weight `wt` is `0`. The trivial representation is unitary, irreducible and not tempered, and
it has the infinitesimal character of the weight `0`. The unitary principal series induced
from the characters `z ↦ (z/|z|)` and `z ↦ (z/|z|)⁻¹` of the diagonal torus has the same
infinitesimal character, so (2) fails.

## Sources

- Badulescu–Renard, *Unitary dual of GL(n) at archimedean places and global
  Jacquet–Langlands correspondence*, Compositio Math. 146 (2010). §7.1 (printed
  pp. 1129–1130): for an essentially square-integrable `δ`, `ν_δ = ν^{α₀}` with `α₀ > 0` the
  smallest real number for which `δ × ν^{α₀} δ` is reducible (Definition 7.1); `u(δ, k)` the
  Langlands quotient of `ν_δ^{(k-1)/2} δ × ⋯ × ν_δ^{-(k-1)/2} δ`, (7.1)–(7.2); and
  `π(δ, k; α) = ν_δ^α u(δ, k) × ν_δ^{-α} u(δ, k)`, (7.3). §7.2, Theorem 7.2 (printed p. 1130):
  under Tadić's hypotheses U(0)–U(4), the irreducible unitary representations form a free
  commutative monoid under `×` with basis the `u(δ, k)` and `π(δ, k; α)`, `δ` unitary,
  `α ∈ ]0, 1/2[`. Products of basis elements are irreducible and unitary, and every
  irreducible unitary representation is such a product, unique up to permutation. The
  discussion after the theorem (printed pp. 1130–1131) records the hypotheses for the
  archimedean fields; for `ℂ`, `u(δ, k)` is a unitary character. §9.1 (printed p. 1132):
  for `A = ℂ` the essentially square-integrable representations are the characters
  `δ = γ(x, y) : z ↦ z^x z̄^y` of `ℂˣ` (`x - y ∈ ℤ`). Proposition 9.1: `δ × ν^α δ` is
  reducible for `α = 1` and irreducible for `0 ≤ α < 1`, so `ν_δ = ν`, with `ν(z) = |z|²`.
- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.2, (3.3)–(3.5), printed p. 109. The
  archimedean component is unitarily induced from the Borel subgroup by the `n` characters
  `z ↦ z^{p_i + (n-1)/2} z̄^{q_i + (n-1)/2}` of `ℂˣ`, `p_i, q_i ∈ ℤ` (3.3). These characters
  are unitary, with `p_i + q_i = 1 - n` (3.4), and the `p_i` are pairwise distinct (3.5,
  regularity). On printed p. 111 the representation is `θ`-stable for the involution `θ`
  attached to any unitary group.

## Derivation

The infinitesimal character of `γ(x₁, y₁) × ⋯ × γ(x_n, y_n)` is given by the multisets
`{x_i}` on the holomorphic factor and `{y_i}` on the antiholomorphic factor, with the
convention for which the trivial representation, a quotient of the product of the
`γ(ρ_i, ρ_i)` with `ρ = ((n-1)/2, …, -(n-1)/2)`, has the infinitesimal character of the
weight `0`. So the infinitesimal character of highest weight `wt = (-w₀κ, κ)` is given by
`X = {-κ(n-1-k) + ρ_k}` and `Y = {κ(k) + ρ_k}`. Since `κ` is strictly decreasing, the
elements of `X` are distinct, any two of them differ by an integer of absolute value at least
`2`, and all lie in `(n-1)/2 + ℤ`; the same holds for `Y`. Moreover `Y = -X` as
multisets: `-(-κ(n-1-k) + ρ_k) = κ(n-1-k) + ρ_{n-1-k}`.

- **Uniqueness and existence.** By Theorem 7.2 a unitary irreducible `Π` is a product of
  basis elements. A factor `u(δ, k)` with `k ≥ 2` contributes exponents with consecutive
  differences `1` (as `ν_δ = ν = γ(1, 1)`), and a factor `π(δ, k; α)` contributes two
  exponents differing by `2α ∈ ]0, 1[`. Neither occurs in `X`, so `Π = δ₁ × ⋯ × δ_n` with
  unitary characters `δ_i = γ(x_i, y_i)`, `{x_i} = X`, `{y_i} = Y`. Unitarity gives
  `Re(x_i + y_i) = 0`, and `x_i`, `y_i` are real, so `y_i = -x_i`. Hence `Π` is the product of
  the `γ(x, -x)` with `x ∈ X`, which is unique up to permutation, and two such products are
  unitarily equivalent. Conversely this product is irreducible and unitary by Theorem 7.2
  (`2x ∈ ℤ`, so `γ(x, -x)` is a character of `ℂˣ`), and it has the infinitesimal character
  `(X, -X) = (X, Y)`. Its `U(n)`-finite vectors are smooth, and differentiating along curves
  gives the action `lie` of the structure `ComplexGroupRepresentation n`. This proves (1)
  and (2).
- **Stability.** Let `θ(g) = σ(g)⁻¹` as in (3). `P ∘ θ` is unitary and topologically
  irreducible, and its `U(n)`-finite vectors are those of `P` because `θ(U(n)) = U(n)`.
  The real differential of `θ` is `X ↦ -J X* J`. Through the real embedding
  `X ↦ (X, X̄)` of `𝔤𝔩_n(ℂ)` into `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`, it sends `(X, X̄)` to `(Y, Ȳ)` with
  `Y = -J X̄ᵀ J` and `Ȳ = -J̄ Xᵀ J̄`. So its complex-linear extension is
  `(A, B) ↦ (-J Bᵀ J, -J̄ Aᵀ J̄)` (`J` may have nonreal entries). It exchanges the two
  factors, composed with the Chevalley involution `A ↦ -Aᵀ` and conjugation by `J` or by
  `J̄`. The Chevalley involution takes an
  irreducible representation of highest weight `λ` to one of highest weight `-w₀λ`, and inner
  automorphisms preserve highest weights. So `P ∘ θ` has the infinitesimal character of
  `(-w₀κ, -w₀(-w₀κ)) = (-w₀κ, κ) = wt`. By (2) there is a unitary `U` with
  `U P(g) = (P ∘ θ)(g) U = P(θ g) U`. This is the `θ`-stability of Clozel 1991, p. 111.

## Use

S11.2 is one of the inputs of the twisted traces `HasTwistedTracesOfWeight` in the
derivation of `Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair` and `CompactPlacePair`
(design note, §5.5–5.6). For a unitary irreducible `Π` and a nonzero intertwiner `A` of `Π`
with `Π ∘ θ`, the twisted trace of the Lefschetz function is a multiple of the twisted
Euler–Poincaré number of `Π`. If `Π` has the infinitesimal character of `wt`, (2) identifies
`Π` with the representation of (1), and `TwistedEulerPoincareValueStatement` gives the value
`±2^n`. Statement (3) shows that intertwiners exist (`TwistedIntertwinerScalarStatement`
then makes them scalar multiples of one with square `1`).
