# The archimedean coefficient systems of the unitary group of a Harris datum

Module `Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient`, namespaces
`Langlands.Global.ArchimedeanGL` (embedding indices) and `Langlands.Shimura` (everything else).

Let `D : CentralSimpleUnitaryData E K A n` be a central simple CM datum: `E` is a totally real
number field, `K` a totally imaginary quadratic extension of `E`, and `A` a central simple
`K`-algebra of degree `n` with an involution of the second kind. Let
`G₀ = D.rationalUnitaryGroupScheme` be its unitary group over `ℚ`. Let
`C : HarrisSignatureCharts D.toSecondKindInvolution n Φ` be Harris signature charts (module
`HarrisLevels`). For each real embedding `τ : E →+* ℝ`, `C.equiv τ` identifies `ℝ ⊗_{E,τ} A` with
`M_n(ℂ)`. It is complex linear through the embedding `Φ τ : K →+* ℂ` (`C.center`: the image of
`k ∈ K` is the scalar `Φ τ (k)`). It carries the involution to `X ↦ J_τ X^* J_τ` (`C.compatible`),
where `J_τ = diag(1, …, 1, -1)` at the distinguished embedding `C.distinguished` and `J_τ = 1`
elsewhere. The module `UnitaryLocalPoints` identifies `G₀(ℝ)`, the points
`PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)`, with the unitary group
`(harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary = ∏_τ U(p_τ, q_τ)` through
these charts (`unitaryArchimedeanChartEquiv C`). Here `(p_τ, q_τ)` is `(n - 1, 1)` at the
distinguished embedding and `(n, 0)` elsewhere.

This module defines the finite-dimensional coefficient system `ξ` of Clozel (1991), §3.3, with
which a cohomological archimedean representation of `G₀(ℝ)` has nonzero `(𝔤, K)`-cohomology. Its
input is a highest weight `wt : EmbeddingIndex K → Fin n → ℤ` of `GL_n` over `K`, in the
convention of `Langlands.Global.ArchimedeanGL.IsHighestWeightCharacter` (module
`Automorphic/RegularAlgebraic`). The Lean variable is called `wt`, and this page writes `μ` for
it. At the real place `τ`, `ξ` has highest weight `(-μ_{Φ τ}(n - 1), …, -μ_{Φ τ}(0))`, where
`μ_{Φ τ}` is the weight of `μ` at the embedding `Φ τ`. This is the contragredient of the
irreducible representation of highest weight `μ_{Φ τ}`. The section "Which coefficient system"
explains why the contragredient appears.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`; PDF page = printed page − 95.
  - §3.2, printed pp. 115–116. Clozel computes the Euler–Poincaré characteristic
    `ep(θ, ρ ⊗ ξ)` through the `K`-types `V_i = Λ^i 𝔭 ⊗ ξ̃` (p. 115), where `ξ̃` is the
    contragredient of `ξ`. On p. 116 he writes: "d'après le lemme de Wigner [6],
    `ep(θ, ρ ⊗ χ) = 0` si `X_ρ ≠ X_{ξ̃}`". Here `X_ρ` is the infinitesimal character of `ρ`, and
    the `χ` of this printed formula is the `ξ` of p. 115. Cohomology of `ρ ⊗ ξ` therefore
    requires `ρ` to have the infinitesimal character of the contragredient `ξ̃`.
  - §3.3, "Préliminaires archimédiens : descente", printed pp. 116–118. `U` is a real unitary
    group with `U(ℝ) ≅ U(p, q)`, and "nous identifierons `U(ℂ)` à `GL(n, ℂ)`" (p. 116). The base
    change `π_ℂ` of the L-packet `Π_ℝ` is unitarily induced from the characters
    `χ_i = z^{p_i + (n-1)/2} z̄^{q_i + (n-1)/2}`, where `p_i + q_i = 1 - n` and
    `p_1 > p_2 > … > p_n` (pp. 116–117). The Langlands parameter is `ψ(z) = z^μ z̄^{-μ}` with
    `μ = (p_1 + (n-1)/2, …, p_n + (n-1)/2)` (Clozel's `μ`, not the `μ` of this page). With `δ = ((n-1)/2, (n-3)/2, …, -(n-1)/2)`, "la
    représentation rationnelle de `U` (isomorphe à `GL(n)` sur `ℂ`) associée à `Π_ℝ` a pour plus
    haut poids `ν = μ - δ = (p_1, p_2 + 1, …, p_n + (n - 1))`". Clozel adds that it is the
    coefficient system of `Π_ℝ` "puisqu'il a même caractère central et caractère infinitésimal
    que celui-ci" (p. 117). Lemma 3.8 (p. 116): `π_ℂ` descends to an L-packet `Π_ℝ` of discrete
    series. Lemma 3.9 (p. 118): for `ρ ∈ Π_ℝ`, `H^i(𝔲, K, ρ ⊗ ξ^ν) ≅ ℂ` for `i = pq` and `0`
    otherwise, where `𝔲 = Lie U(ℝ) ⊗ ℂ` and `ξ^ν` is "la représentation rationnelle, absolument
    irréductible, de plus haut poids `ν`".
  - Printed p. 129. For each infinite place `v` of the totally real field, applying the
    constructions of §§3.3–3.4 to the base change at `v` of the representation of the division
    algebra gives a rational representation `ξ_v` of `U(F_v)`. Proposition 4.11(ii) asserts
    `ep(𝔤_v, K_v; τ_v ⊗ ξ_v) ≠ 0` for `v | ∞`.
- D. A. Vogan, Jr. and G. J. Zuckerman, *Unitary representations with non-zero cohomology*,
  Compositio Math. 53 (1984), 51–90, source `vogan-zuckerman-1984-unitary-nonzero-cohomology`,
  SHA-256 `ccaaf5ad243ccb85d3db629ff7677ca5b80b7e2d71e502d21fa1b773863b78a4`, §5, printed
  pp. 73–74. Here `𝔮 = 𝔩 + 𝔲` is a `θ`-stable parabolic subalgebra and `λ : 𝔩 → ℂ` is
  admissible in the sense of (5.1), p. 73: `λ` is the differential of a unitary character of
  `L`, and `⟨α, λ|_𝔱⟩ ≥ 0` for every root `α` of `𝔲`. Theorem 5.3(b), p. 74: the centre of the
  enveloping algebra acts on `A_𝔮(λ)` by `χ_{λ+ρ}`. When `λ|_𝔥` is dominant integral for the
  chosen positive roots `Δ⁺(𝔤, 𝔥)`, this is the infinitesimal character of the irreducible
  finite-dimensional representation of highest weight `λ|_𝔥`. Admissibility alone does not
  give integrality, so the theorem itself makes no such identification. Theorem 5.5, p. 74:
  let `F` be a finite-dimensional irreducible representation of `𝔤` of lowest weight
  `-γ ∈ 𝔥^*` with respect to `Δ⁺(𝔤, 𝔥)`. Then
  `H^i(𝔤, 𝔨, A_𝔮(λ) ⊗ F) ≅ H^{i-R}(𝔩, 𝔩 ∩ 𝔨, ℂ)` with `R = dim 𝔲 ∩ 𝔭` if `γ = λ|_𝔥`, and
  `H^i(𝔤, 𝔨, A_𝔮(λ) ⊗ F) = 0` otherwise. The vanishing is "an immediate consequence of
  Theorem 5.3(b) and Wigner's lemma". In the dominant integral case the coefficient with
  nonzero cohomology, of lowest weight `-λ|_𝔥`, is therefore the contragredient of the
  finite-dimensional representation of highest weight `λ|_𝔥`, which has the infinitesimal
  character of `A_𝔮(λ)`. The weights compared in this module are integral (see "Which
  coefficient system" below).

Clozel's totally real field `F`, CM field `F_c` and unitary group `U` are `E`, `K` and the
unitary group over `E` whose restriction of scalars to `ℚ` is `G₀`. So `G₀(ℝ) = ∏_{v | ∞} U(F_v)`,
and Clozel's `⊗_v ξ_v` is one representation of `G₀(ℝ)`. This module treats all real places at
once.

## Definitions

### Embedding indices

- `ArchimedeanGL.embeddingIndexOf K φ` is the embedding index of a complex embedding `φ` of `K`
  (`EmbeddingIndex K` indexes the complex coordinates `embeddingComponent K j` of `K ⊗ ℝ` in
  `RegularAlgebraic`). It is the
  real place of `φ` when `φ` is real. Otherwise it is the complex place `w` of `φ` with the
  coordinate `false` when `φ` is the chosen embedding `w.embedding` and `true` when `φ` is its
  conjugate.
- `indexEmbedding_embeddingIndexOf`: the embedding read off by
  `Langlands.Global.ArchimedeanLieTransport.indexEmbedding` at `embeddingIndexOf K φ` is `φ`.
  `embeddingIndexOf_injective` follows. The weight of `μ` "at the embedding `φ`" is therefore
  `μ (embeddingIndexOf K φ)`. In `IsHighestWeightCharacter` this is the weight read in the
  coordinate `embeddingComponent K (embeddingIndexOf K φ)`, which restricts to `φ` on `K`
  (`ArchimedeanLieTransport.embeddingComponent_mixedEmbedding`).

### The complexified Lie algebra and its real form

- `HarrisUnitaryLieAlgebra n I` is the complex Lie algebra `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. It is a type
  synonym for `I → Matrix (Fin n) (Fin n) ℂ` with the ring and `ℂ`-algebra structure of the
  product and the commutator bracket (`lie_def`, `matrices_lie`). `mk` and `matrices` convert
  between elements and families of matrices. The `@[ext]` lemma and the simp lemmas
  `matrices_mk`, `mk_matrices`, `matrices_add`, `matrices_smul`, `matrices_mul` express the
  algebra operations componentwise.
- `harrisUnitaryRealForm n I d` is `𝔤₀ = {X | X + σ(X) = 0}` for
  `σ = harrisArchimedeanInvolution n I d`. Componentwise, `X_i + J_i X_i^* J_i = 0`, so
  `𝔤₀ = ∏_i 𝔲(p_i, q_i)` is the Lie algebra of `σ.unitary`. Since `𝔲(p, q) ⊕ i 𝔲(p, q) = 𝔤𝔩_n(ℂ)`,
  the map `X ⊗ z ↦ z X` identifies `𝔤₀ ⊗_ℝ ℂ` with `HarrisUnitaryLieAlgebra n I` for every `d`.
  This identification extends the inclusion `U(p, q) ⊂ GL_n(ℂ)` holomorphically. It is the
  identification used for all highest weights below.

### Tangent curves and differentials

- `IsHarrisUnitaryTangent γ X`: `γ : ℝ → σ.unitary` satisfies `γ 0 = 1`, and every matrix entry
  `t ↦ γ(t)_i(a, b)` has derivative `X_i(a, b)` at `t = 0`. A curve in `σ.unitary` has its
  tangent vector in `𝔤₀`. Conversely, every `X ∈ 𝔤₀` is the tangent vector of `t ↦ exp(t X)`.
- `IsHarrisUnitaryDifferential ξK ξ`: the `ℂ`-linear Lie algebra representation
  `ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W` is the differential of the group
  representation `ξK : Representation ℂ σ.unitary W`. For every tangent curve `γ` with tangent
  vector `X`, every vector `w` and every linear form `ℓ`, the function `t ↦ ℓ(ξK(γ t) w)` has
  derivative `ℓ(ξ X w)` at `0`. The condition constrains `ξ` on `𝔤₀`, and then on all of
  `𝔤₀ ⊗ ℂ` by `ℂ`-linearity.

### Highest weights

- `IsHarrisUnitaryHighestWeight ξ κ` for `κ : I → Fin n → ℤ`: there is a nonzero `w ∈ W` killed
  by every `X` whose components are strictly upper triangular, on which every `X` with diagonal
  components acts by `∑_i ∑_k κ_i(k) X_i(k, k)`. For an irreducible finite-dimensional `ξ`, this
  says that `ξ` has highest weight `κ` for the Borel subalgebra of upper triangular matrices.
  The convention is the one of `IsHighestWeightVector` in `RegularAlgebraic`.

### Clozel's coefficient system

- `clozelCoefficientWeight Φ μ : (E →+* ℝ) → Fin m → ℤ` is the weight
  `τ ↦ -w₀ μ_{Φ τ} = (-μ_{Φ τ}(m - 1), …, -μ_{Φ τ}(0))`, where
  `μ_{Φ τ} = μ (embeddingIndexOf K (Φ τ))`. `clozelCoefficientWeight_strictAnti`: if every
  `μ_j` is strictly decreasing, so is every `clozelCoefficientWeight Φ μ τ`.
- `HarrisSignatureCharts.IsClozelCoefficient C μ ξK ξ` holds when the following four
  conditions hold.
  1. `W` is finite-dimensional over `ℂ`.
  2. `ξ` is an irreducible representation of `∏_τ 𝔤𝔩_n(ℂ)`
     (`Langlands.Archimedean.IsIrreducibleLieRepresentation`, module
     `SpecialUnitaryRegularCohomologyStatement`).
  3. `ξ` has highest weight `clozelCoefficientWeight Φ μ`.
  4. `ξ` is the differential of the representation `ξK` of
     `(harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary`.
- `CentralSimpleUnitaryData.unitaryArchimedeanCoefficient D C ξK` is `ξK` read on
  `G₀(ℝ) = PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)`. It is `ξK` composed with
  `D.unitaryArchimedeanChartEquiv C` (`unitaryArchimedeanCoefficient_apply`). For `ξK` as in
  `IsClozelCoefficient C μ ξK ξ`, this is Clozel's `⊗_{v | ∞} ξ_v` as a representation of `G₀(ℝ)`.

An irreducible finite-dimensional representation of the finite product `∏_τ 𝔤𝔩_n(ℂ)` is the
external tensor product of irreducible representations of the factors. So condition 3 says
that the factor at `τ` has highest weight `-w₀ μ_{Φ τ}`, the highest weight of the contragredient
of the irreducible representation `V_{μ_{Φ τ}}` of `GL_n(ℂ)`.

## Which coefficient system

The chart `C.equiv τ` is complex linear through `Φ τ`. So the inclusion
`U(p_τ, q_τ) ⊂ GL_n(ℂ)` and the factor `GL_n(K_w) = GL_n(ℂ)` of `GL_n(K ⊗ ℝ)` at the place `w`
of `Φ τ` use the same coordinate. This is the holomorphic identification
`𝔤₀ ⊗ ℂ ≅ 𝔤𝔩_n(ℂ)`. Let `Π` be a cohomological conjugate self-dual representation of `GL_n`
over `K` whose infinitesimal character has highest weight `μ` in the sense of
`IsHighestWeightCharacter`. Its component at `w` has infinitesimal character
`(μ_{Φ τ} + δ, μ_{\overline{Φ τ}} + δ)` on `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`, with `δ` the half-sum of the
positive roots. When Clozel's identification of `U(ℂ)` with `GL(n, ℂ)` is taken to be the
holomorphic one, his `ψ(z) = z^μ z̄^{-μ}` shows that `μ_{Φ τ}` is his `ν = μ - δ` (p. 117).
Base change from `U(p_τ, q_τ)` keeps the holomorphic half of the infinitesimal character. So a
representation `ρ` of `U(p_τ, q_τ)` attached to `Π` has the infinitesimal character of `V_{μ_{Φ τ}}`, as Clozel says on p. 117. By
Wigner's lemma, in Clozel's own statement on p. 116 (it also gives the vanishing half of
Vogan–Zuckerman, Theorem 5.5), `H^*(𝔲, K; ρ ⊗ ξ)` can be nonzero only when `ρ` has the
infinitesimal character of the contragredient of `ξ`. For such `Π` the weight `μ_{Φ τ}` is
integral and dominant (nonincreasing; strictly decreasing under
`IsRegularHighestWeightCharacter`), so `V_{μ_{Φ τ}}` exists, and in Theorem 5.5 `γ` is dominant
integral.
The coefficient system is therefore `ξ = V_{μ_{Φ τ}}^∨`, of highest weight `-w₀ μ_{Φ τ}`. This
is the module's `clozelCoefficientWeight`.

As printed, Lemma 3.9 tensors `ρ` with `ξ^ν` itself, whose infinitesimal character is that of
`Π_ℝ` (p. 117). Read literally with Clozel's p. 116 statement of Wigner's lemma, this cohomology
vanishes unless `V_ν` is isomorphic to its contragredient. The module takes the coefficient
system for which the cohomology in Lemma 3.9 and in Proposition 4.11(ii) is nonzero.

The case `n = 1` checks the sign. Then `U(1) = {u ∈ ℂ | u ū = 1}`, and the character
`ρ(u) = u^k` has base change `z ↦ ρ(z / z̄) = z^k z̄^{-k}` on `K_w^× = ℂ^×`, in the coordinate
`Φ τ`. Here `μ_{Φ τ} = k`. The space `H^0(𝔲, K; ρ ⊗ ξ)` is nonzero exactly when `ρ ⊗ ξ` is
trivial, that is `ξ(u) = u^{-k}`, of highest weight `-k = -w₀ μ_{Φ τ}`.

The other identification of `U(ℂ)` with `GL_n(ℂ)` is `g ↦ J ᵗg⁻¹ J`, which is complex
conjugation on `U(p, q)`. It extends the conjugate chart, which is complex linear through the
conjugate embedding `\overline{Φ τ}`. Since `V_λ(ᵗh⁻¹) ≅ V_{-w₀ λ}(h)`, the representation `ξ`
has highest weight `μ_{Φ τ}` in that identification. By the conjugate self-duality of `Π`,
`μ_{Φ τ} = -w₀ μ_{\overline{Φ τ}}`. This is the same rule read at the conjugate embedding: the
coefficient has highest weight `-w₀` of the weight of `μ` at the embedding through which the
identification is complex linear. The module states the rule in the holomorphic identification
fixed by the charts.

## Uniqueness and existence

The following facts are standard, and this module does not prove them. They make a statement
that quantifies over all `(W, ξK, ξ)` with `IsClozelCoefficient C μ ξK ξ` equivalent to one made
for a single choice.

- By the theorem of the highest weight, an irreducible finite-dimensional representation `ξ` of
  the reductive Lie algebra `∏_τ 𝔤𝔩_n(ℂ)` is determined up to isomorphism by its highest weight.
  Every irreducible finite-dimensional representation of `𝔤𝔩_n(ℂ)` has a highest weight, since
  the centre acts by scalars.
- `ξK` is determined by `ξ`. For `X ∈ 𝔤₀`, the differential condition for the curve
  `s ↦ exp(s X)` and the vectors `ξK(exp(t X)) w` shows that `t ↦ ξK(exp(t X)) w` solves
  `F' = ξ(X) F` on the finite-dimensional `W`, so `ξK(exp(t X)) = exp(t ξ(X))`. Each `U(p, q)` is
  connected, so `σ.unitary` is generated by exponentials.
- For `μ` dominant (`μ_j` nonincreasing), such a triple exists: the algebraic representation of
  `∏_τ GL_n(ℂ)` of highest weight `clozelCoefficientWeight Φ μ`, restricted to
  `σ.unitary ⊂ ∏_τ GL_n(ℂ)`, with its differential. For regular `μ` (`μ_j` strictly
  decreasing), the coefficient weight is regular (`clozelCoefficientWeight_strictAnti`).

## Design

- The coefficient system is characterized at the level of the complexified Lie algebra, through
  the irreducibility of `ξ`, its highest weight, and the relation between `ξ` and the group
  representation `ξK`. This avoids algebraic representations of the group scheme of `G₀ ⊗ ℂ`.
  `Langlands.Archimedean.IsIrreducibleLieRepresentation` and the highest-weight convention of
  `RegularAlgebraic` are reused.
- The differential condition uses curves in the matrix model `σ.unitary` rather than a Lie group
  structure on `G₀(ℝ)`. The model is a subgroup of the units of
  `∏_τ M_n(ℂ)`, where derivatives of matrix entries are elementary.
- The weight is integer-valued, as for Clozel's algebraic representations. A Library highest
  weight `μ : EmbeddingIndex K → Fin n → ℂ` in `IsHighestWeightCharacter` is its cast.
