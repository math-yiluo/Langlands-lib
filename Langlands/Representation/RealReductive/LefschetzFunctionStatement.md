# Lefschetz functions for an involution `θ(g) = s(g)⁻¹`

Module `Langlands.Representation.RealReductive.LefschetzFunctionStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`LefschetzFunctionStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with a Borel measurable structure on `G` (as the subgroup `⊤`),
and does not prove it. It is the general statement of the entry S11.1 of the design note
`notes/representation/real-reductive-groups-design.md` (WP11), clause (i) with the support
condition. The orbital integrals (ii), (iii) of S11.1 need `θ`-regularity and twisted
orbital integrals on a general `G`, which this file does not define; the design note states
them for `GL_n(ℂ)`, as `TwistedEulerPoincareFunctionStatement`.

## Statement

Let `K = R.maximalCompact` and `𝔤_ℂ = R.complexLieAlgebra`.

- **The involution.** `s : AlgebraInvolution ℝ 𝔸` (a linear, unital,
  multiplication-reversing involution of `𝔸`) commutes with the involution `†` of `R`, and
  `θ : G →* G` satisfies `θ(g) = s(g)⁻¹` in `𝔸ˣ` (through `R.toUnits`); such a `θ` exists
  exactly when `s` maps the image of `G` into itself, and it is then unique. Since `s`
  commutes with `†`, `θ` preserves `K = {g | g† g = 1}`. The `ℂ`-linear map
  `dθ : 𝔤_ℂ → 𝔤_ℂ` satisfies `dθ(1 ⊗ X) = 1 ⊗ Y` whenever `X, Y` lie in the real Lie
  algebra `R.lieAlgebra ⊆ 𝔸` and `Y = −s(X)`; this determines `dθ`, the complexified
  differential of `θ`.
- **The coefficients.** `F` is a finite-dimensional continuous representation of `G` (a
  `HilbertRepresentation` with finite-dimensional space), `(ρF, dF)` its Harish-Chandra
  module, and `θ_F` a bounded operator with `θ_F F(g) = F(θ g) θ_F` for all `g` and
  `θ_F² = 1` (so `(F, θ_F)` is a representation of `G ⋊ ⟨θ⟩`); `θ_FK` is its restriction to
  the Harish-Chandra space of `F`.
- `μ` is a Haar measure on `G` and `W` a neighbourhood of `K`.

Then there is `φ : G → ℂ`, smooth (for the exponential charts `R.expChartedSpace`), compactly
supported, with `tsupport φ ⊆ W`, and bi-`K`-finite (the span of the functions
`g ↦ φ(k₁ g k₂)`, `k₁, k₂ ∈ K`, is finitely generated), such that for

- every admissible Hilbert representation `ρ` of `G` (`IsAdmissibleLC ρ.action K`) whose
  Harish-Chandra module `(ρK, dρ)` has finite length,
- every bounded operator `I` on its space with `I ρ(g) = ρ(θ g) I` for all `g` and `I² = 1`,
  with restriction `IK` to the Harish-Chandra space,

there is `e : ℂ` with

- `R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (IK ⊗ θ_FK) e`: in each degree `q` the
  operator `θ^{(q)}` of `H^q(𝔤, K; ρ ⊗ F)` induced by the cochain map
  `c ↦ (IK ⊗ θ_FK) ∘ c ∘ Λ^q dθ` exists, and `e = ∑_q (-1)^q tr θ^{(q)}`
  (module `Langlands.Representation.RealReductive.Cohomology`); and
- `HasTwistedTraceOn ρ.action ⊤ μ φ I e`: the operator `ρ(φ) I = ∫_G φ(g) ρ(g) I dμ(g)`
  is trace class with trace `e`.

So `tr(ρ(φ) I_ρ) = ep(θ, ρ ⊗ F; I_ρ, θ_F) = ∑_i (-1)^i tr(θ^{(i)} | H^i(𝔤, K; ρ ⊗ F))`.
For an involution `dθ⁻¹ = dθ`, so the cochain map is also `c ↦ (I ⊗ θ_F) ∘ c ∘ Λ^q dθ⁻¹`,
the transport of structure by `θ`. The identity holds for every admissible `ρ` of finite
length, tempered or not. The cohomology is that of the full `𝔤`: for `G = ℂ^×`,
`s(z) = z̄`, trivial `ρ` and `F` and `I = θ_F = 1`, `H⁰` and `H¹` are one-dimensional,
`dθ = −1` on the radial direction, and `e = 1 − (−1) = 2`.

## Sources

- Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991), §7,
  Proposition 12, printed p. 615, and its proof, pp. 615–616. The first paragraph of §7
  (printed p. 615) fixes the setting: `G` of Harish-Chandra's class, not necessarily
  connected, an automorphism `α` of finite order preserving `K`, and a finite-dimensional
  representation `E` of `G⁺ = G ⋊ ⟨α⟩` (Labesse writes `F`). Proposition 12 gives
  `f_{α,E} ∈ C_c^∞(G)` with `tr(π(α) π(f_{α,E})) = ∑_i (-1)^i tr(α* | H^i(𝔤, K; π ⊗ Ě))`
  for every admissible representation `π` of finite length of `G⁺`. Here `α = θ`, and the
  representation `(ρ, I)` of `G ⋊ ⟨θ⟩` is Labesse's `π`. Substitute `E = F^∨`, so that
  `Ě = F` is the coefficient of this statement. Labesse's function is the regularization by
  an Arthur multiplier `φ` with `φ̂(ν_E) = 1` of the measure on `K` with density
  `k ↦ conj χ_{P,E}(αk)`, `χ_{P,E}` the character of `∑_i (−1)^i Λ^i 𝔭_ℂ ⊗ E` on
  `K ⋊ ⟨α⟩` (printed p. 615; the bar is dropped in the text of p. 616). The representations
  `Λ^i 𝔭` are real and `conj tr F^∨(x) = tr F(x)` on the compact group `K ⋊ ⟨θ⟩`, so the
  density becomes `tr(F(k) θ_F) · det(1 − Ad(k ⋊ θ) | 𝔭)` and the normalization becomes
  `α̂(χ_{F^∨}) = 1`. The proof on p. 616 normalizes the multiplier at one infinitesimal
  character. The coefficient `F` of the statement may be reducible, and even without a
  proper `θ_F`-stable submodule it can have several infinitesimal characters (for
  `G = ℝ_{>0}` with `θ(t) = t⁻¹`, `F(t) = diag(t, t⁻¹)` and `θ_F` the swap). The same proof
  works with a multiplier normalized at all the infinitesimal characters `ν_1, …, ν_k` of
  the irreducible constituents of `F^∨` under `G`. Such a multiplier exists with any given
  exponential type `r > 0`: the transform `φ̂_0` of a `W`-invariant smooth density of
  integral `1` supported in the ball of radius `r` and concentrated near `0` is close to `1`
  at the finitely many `ν_j`, so non-zero there; the `W`-invariant polynomials separate the
  finitely many `W`-orbits, so some `W`-invariant polynomial `P` has `P(ν_j) = 1 / φ̂_0(ν_j)`;
  and `P φ̂_0` is the transform of a `W`-invariant constant-coefficient derivative of the
  density, with the same support. With this multiplier the argument of p. 616 applies to
  every admissible `π` of finite length of `G⁺` along a composition series of `π` as a
  `G⁺`-module. A factor whose restriction to `G` is a sum of summands permuted by the
  twist contributes `0` to both traces. A factor irreducible under `G`, with infinitesimal
  character `ν`, has `π(f) = α̂(ν) π(μ)`, and its Lefschetz number vanishes unless `ν` is one
  of the `ν_j` (Wigner's lemma along a composition series of `F`), where `α̂(ν) = 1`.
  Proposition 4 (printed p. 611) gives the regularization of a
  `K`-finite measure on `K` as a smooth, compactly supported, bi-`K`-finite function with
  the multiplied traces. The traces are `tr(ρ(φ) I) = tr(I ρ(φ))`, the order of Labesse's
  `tr(π(α) π(f))`.
- **Support in an arbitrary neighbourhood `W`** (derived). The regularization of a measure
  on `K` by a multiplier given by a Paley–Wiener function of exponential type `r` is
  supported in `K · exp(𝔭_r)`, which lies in `W` for small `r` since `K` is compact. This
  is the support clause (M3) of the multiplier item S11.0 of the design note, used for the
  measure above. Arthur, *A Paley-Wiener theorem for real reductive groups*, Acta Math. 150
  (1983), Theorem III.4.2 (printed pp. 86–88) and Corollary 4.3 (printed p. 88), prints the
  support bound for multipliers applied to `K`-finite functions, not to measures on `K`, and
  Labesse's Proposition 4 does not state the radius. The radius input is derived from the
  proof of Proposition 4, which constructs the regularization through Arthur's
  Paley–Wiener theorem (Arthur 1983, Theorem III.4.1, printed p. 85: for each finite set
  of `K`-types, the functions supported in the ball of radius `N` correspond to the
  Paley–Wiener functions of exponential type `N`). The operator of the induced
  representation `I(σ, ν)` defined by a measure supported on `K` does not depend on `ν` in
  the compact picture, so the transform of the regularization is `φ̂(ν)` times a function
  independent of `ν`, of the exponential type `r` of `φ̂`, and the regularization is
  supported in the ball of radius `r`, which is `K · exp(𝔭_r)`.
- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.2, printed p. 110: the action
  `θλ(X) = (I_θ ⊗ θ_ξ)(λ(θX))` of `θ` on the cochains `Hom_K(Λ^i 𝔭, ρ)`, which is the cochain
  map of this statement, and the involution `θ` of `GL_n(ℂ)`, the complex conjugation with
  respect to a unitary group, which is `θ(g) = s(g)⁻¹` for `s(X) = J X* J`.

## Scope: groups outside Harish-Chandra's class

Labesse's Proposition 12 applies when `G` is of Harish-Chandra's class. For a group of the
linear class this is the condition `R.IsInnerType` (module
`Langlands.Representation.RealReductive.InnerType`); the finiteness of the component group
and of the centre of the derived group hold in the linear class. The statement covers every
group of the linear class, for instance the orthogonal group `O(J, ℝ)` of the form
`J = [[0, 1], [1, 0]]` of §1.7 of the design note with `s` the transpose, where `J` acts by
`−1` on the abelian Lie algebra. For such groups the statement is derived from
Proposition 12 for the identity component `G⁰`, which is connected, hence of inner type and
of Harish-Chandra's class. Let `K⁰ = K ∩ G⁰`, the identity component of `K`; the Cartan
decomposition gives `G = K G⁰`, so `Γ = K / K⁰ = G / G⁰` is finite.

1. **Cohomology.** `K` acts on the cochains `Hom_{K⁰}(Λ^q 𝔭, ρ ⊗ F)` by
   `k · c = (ρ ⊗ F)(k) ∘ c ∘ Λ^q Ad(k)⁻¹`, through `Γ`, commuting with the differential, and
   the invariants are the cochains relative to `K`. The average `P = |Γ|⁻¹ ∑_{γ ∈ Γ} γ` is a
   projection commuting with the differential, so `H^q(𝔤, K; ρ ⊗ F) = P H^q(𝔤, K⁰; ρ ⊗ F)`.
   The twisted cochain operator `T` of the statement is also defined relative to `K⁰`
   (`θ` preserves `K⁰`), and `T γ = θ(γ) T`, so `T` commutes with `P` and
   `ep(θ, ρ ⊗ F; I, θ_F) = |Γ|⁻¹ ∑_{γ ∈ Γ} ∑_q (−1)^q tr(γ T | H^q(𝔤, K⁰; ρ ⊗ F))`.
2. **Twists of finite order on the components.** Every coset of the identity component of
   a compact Lie group contains an element of finite order (the closure of the group
   generated by one element `x` is a compact abelian Lie group, a torus times a finite
   group, so `x = a b` with `a` in the torus and `b` of finite order). Choose for each
   `γ ∈ Γ` an element `k_γ ∈ γ` such that `k_γ ⋊ θ` has finite order in `K ⋊ ⟨θ⟩`. Then
   `β_γ = Ad(k_γ) ∘ θ` is an automorphism of `G⁰` of finite order `m_γ` preserving `K⁰`, and
   `γ T` is the twisted cochain operator of `(G⁰, β_γ)` for the operators
   `J_γ = ρ(k_γ) I` and `J_{F,γ} = F(k_γ) θ_F`, which satisfy `J_γ ρ(g) = ρ(β_γ g) J_γ`.
3. **Twisted functions on `G⁰`.** The element `(k_γ ⋊ θ)^{m_γ}` has finite order and
   centralizes `G⁰`; its operators on `ρ` and `F` commute with `G⁰`, `J_γ` and `J_{F,γ}`,
   and split `ρ|_{G⁰} = ⊕_ζ ρ_ζ` and `F = ⊕_η F_η` into eigenspaces. For `b_η` with
   `b_η^{m_γ} = η`, `(F_η, b_η⁻¹ J_{F,γ})` is a representation of `G⁰ ⋊ ⟨β_γ⟩`, and so is
   `(ρ_ζ, a_ζ⁻¹ J_γ)` for `a_ζ^{m_γ} = ζ`; each `ρ_ζ` is admissible of finite length for
   `G⁰`. Proposition 12 for `G⁰`, `β_γ` and `F_η` (with the multiplier normalized at all
   the infinitesimal characters of the constituents of `F_η^∨`, as in *Sources*) gives `f_{γ,η}`, and since both sides are homogeneous in the two operators,
   `f_γ = ∑_η b_η f_{γ,η}` satisfies
   `tr(ρ(f_γ) J_γ) = ∑_q (−1)^q tr(γ T | H^q(𝔤, K⁰; ρ ⊗ F))`, the choice of the `a_ζ`
   dropping out. Its support lies in the neighbourhood `W k_γ⁻¹ ∩ G⁰` of `K⁰`.
4. **One function on `G`.** Put `φ(g) = |Γ|⁻¹ f_γ(g k_γ⁻¹)` for `g ∈ G⁰ k_γ`. The Haar
   measure of `G` restricts to a Haar measure of the open subgroup `G⁰`, and
   `ρ(φ) I = |Γ|⁻¹ ∑_γ ρ(f_γ) ρ(k_γ) I = |Γ|⁻¹ ∑_γ ρ(f_γ) J_γ`, so step 1 gives
   `tr(ρ(φ) I) = ep(θ, ρ ⊗ F; I, θ_F)`. `φ` is smooth with compact support in `W`, and it is
   bi-`K`-finite: `K` is the union of the cosets `K⁰ k_γ`, conjugation by `k_γ` preserves
   `K⁰`, and each `f_γ` is bi-`K⁰`-finite.

For a group of Harish-Chandra's class Proposition 12 applies to `G` itself, and this
reduction is not needed.
