# Projective embedding of a polarized complex torus by theta functions

Module `Langlands.AbelianScheme.ComplexTorusThetaEmbeddingStatement`, namespace
`Langlands.AbelianScheme`. The module states the proposition
`ComplexTorusThetaEmbeddingStatement` and does not prove it.

## Statement

Let `d` be a natural number and `Λ` a `ℤ`-submodule of `Fin d → ℂ` that is
discrete (`DiscreteTopology Λ`) and a full lattice (`IsZLattice ℝ Λ`), with an
integral Riemann form (`ComplexRiemannForm Λ`, module
`Langlands.AbelianScheme.ComplexRiemannStatement`). Then there are a natural
number `N` and a map `θ : (Fin d → ℂ) → Fin (N + 1) → ℂ` such that

1. `θ` is complex differentiable everywhere (`Differentiable ℂ θ`), so its
   coordinates `θ₀, …, θ_N` are entire functions on `ℂ^d`;
2. `θ z ≠ 0` for every `z`: the `θ_k` have no common zero;
3. for all `z` and `w`, there is `c : ℂ` with `θ w = c • θ z` exactly when
   `z - w ∈ Λ`;
4. for all `z`, `v` and `c`, if `fderiv ℂ θ z v = c • θ z` then `v = 0`.

By (2), `z ↦ [θ z]` is a holomorphic map from `ℂ^d` to projective `N`-space.
By (3), it is constant on the cosets of `Λ` and separates distinct cosets. It
therefore induces an injective holomorphic map `ℂ^d / Λ → ℙ^N(ℂ)`. In (3), `c`
is nonzero because `θ w ≠ 0`. The differential at a nonzero vector `y` of the
projection `ℂ^{N+1} ∖ {0} → ℙ^N(ℂ)` has kernel `ℂ y`. So (4) says that the
differential of `z ↦ [θ z]` is injective at every point, and the induced map of
the torus is an immersion.

## Relation to the source

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies
in Mathematics 5, Oxford University Press, 1970; literature ID
`mumford-abelian-varieties-full-scan`, SHA-256
`9541a2e454c78920d4a41b4a78cac36544cd83e99bd1a221e55f25e3f247dcc3`. The scan has
two printed pages on each PDF page; printed pages `p` and `p + 1`, for even `p`,
are on PDF page `(p + 10) / 2`.

- Chapter I, §3, Theorem of Lefschetz (statement printed pp. 29–30, PDF
  pp. 19–20). Let `X = V/U` be a complex torus, `H` a hermitian form on `V`
  such that `E = Im H` is integral on `U × U`, `α : U → ℂ₁^*` a map with
  `α(u₁ + u₂) = α(u₁) α(u₂) e^{iπE(u₁, u₂)}`, and `L = L(H, α)`. Then the
  following are equivalent: (1) a separation condition on subtori;
  (2) `H` is positive definite; (3) the holomorphic sections of `L^{⊗n}` give
  an embedding of `X` as a closed complex submanifold of a projective space,
  for each `n ≥ 3`.
- The proof of (2) ⇒ (3) (printed pp. 30–33, PDF pp. 20–21) takes `n = 3` and
  a basis `θ₀, …, θ_N` of the theta functions for `(3H, α³)`, entire functions
  on `V`. It shows that they have no common zero and defines
  `Θ(π(z)) = (θ₀(z), …, θ_N(z))`. It then shows that `Θ` is injective: if
  `θ_k(z₂) = γ θ_k(z₁)` for all `k` with `γ ∈ ℂ^*`, then `z₁ - z₂ ∈ U`
  (printed pp. 30–32). Finally it shows that `Θ` is injective on tangent
  spaces. It supposes that a tangent vector `∑ αᵢ ∂/∂zᵢ` at `z₀`, not all
  `αᵢ = 0`, maps to `0`. Then there is `α₀ ∈ ℂ` with
  `α₀ φ(z₀) + ∑ αᵢ (∂φ/∂zᵢ)(z₀) = 0` for every section `φ`, and it derives a
  contradiction (printed pp. 32–33). This is condition (4) with `v = (αᵢ)` and
  `c = -α₀`.
- Theta functions for `(3H, α³)` all transform under `z ↦ z + u`, `u ∈ U`, by
  the same nowhere vanishing factor `α(u)³ e^{3πH(z, u) + (3π/2) H(u, u)}`
  (printed p. 30). So `θ(z + u)` is a nonzero multiple of `θ(z)`, which is the
  converse direction of condition (3).

The data match as follows. Take `V = Fin d → ℂ` and `U = Λ`. Write `B` for the
field `realForm` of the Riemann form: it is real bilinear and alternating,
`B(i x, i y) = B(x, y)`, `B(x, i x) > 0` for `x ≠ 0`, and on `Λ` it takes the
integer values of `integralForm`. Then `E = -B` is integral on `Λ × Λ`, and
`H(x, y) = E(i x, y) + i E(x, y)` is a hermitian form with `Im H = E` and
`H(x, x) = B(x, i x) > 0` for `x ≠ 0`, so it is positive definite. A map `α`
as in the theorem exists. Choose a `ℤ`-basis of `Λ` and the integral bilinear
form `F` with `F(eⱼ, eₖ) = E(eⱼ, eₖ)` for `j < k` and `0` otherwise. Then
`E(u, v) = F(u, v) - F(v, u)`, and `α(u) = e^{iπF(u, u)}` works.

J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and
R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
Varieties*, Clay Mathematics Proceedings 4 (2005); literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`. Theorem 6.7
(printed p. 319, PDF p. 331) states that `ℂ^n/Λ` is projective if and only if
it has a Riemann form, in the convention of `ComplexRiemannForm`. For the proof
Milne refers to Mumford, Chapter I.

The proposition is the part of Lefschetz's theorem used to realize the torus
inside projective space. It records the theta map on the universal cover
`ℂ^d`, so that it needs no quotient manifold. It does not state that `θ` is a
basis of theta functions, the degree `n = 3`, or the value of `N`.
