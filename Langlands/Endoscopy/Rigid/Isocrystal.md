# Basic isocrystals and rigid inner twists

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`, SHA-256
`067aa7999a96980da07ebf90ab5cf7b30819a34235460c0818ad6d96dae2cfb3`; numbering of the arXiv
version), §3.1 (Kottwitz's `B(G)` and `B(G)_bas` through the pro-torus `𝔻`), §3.3 (Lemma 3.1,
diagram (3.13), the comparison map (3.14)); Kottwitz's constructions are used as recalled there.
The author's errata (`kaletha-errata-addenda-2024`,
§4) concern §6 and do not affect §3. Throughout the source `F` is a `p`-adic field; the
definitions below need no such hypothesis, and the statements in
`Langlands.Endoscopy.Rigid.IsocrystalStatement` impose it.

## The pro-torus `𝔻` and its extension

- `dSubgroup F K` and `DPoints F K` are `𝔻(K)` for Kottwitz's pro-torus `𝔻 = lim_E 𝔾_m`, where the
  limit is over the finite Galois extensions `E/F` in `K` and the map for `E ⊆ E'` is the
  `[E' : E]`-th power. Levels are indexed by the open normal subgroups `N = Gal(K/E)` (as in
  `Langlands.Endoscopy.Rigid.Gerbe`), and `[E' : E] = [N : N']` is `Subgroup.relIndex`.
  `dAction` is the Galois action, componentwise on the levels.
- `DExtension F K` is an extension `1 → 𝔻 → 𝓔 → Γ → 1` of topological groups (display (3.1)), and
  `DExtension.IsDistinguished inv 𝓔` says that its class is Kottwitz's distinguished element of
  `H²(Γ, 𝔻)`: the image of `1 ∈ ℤ̂ = lim H²(Γ, μ_{[E:F]})` under `𝕞 → 𝔻`, with
  `H²(Γ, μ_n) = ℤ/n` by local class field theory. Projected to the level `E`, this class lies in
  `H²(Γ, Kˣ)` with invariant `1/[E : F]`, which is the condition imposed on the cocycle
  `ξ(σ, τ) = s(σ) s(τ) s(στ)⁻¹` of a continuous section. The pro-torus has the inverse-limit
  topology of the discrete groups `Kˣ`.
- The kernel of `𝓔 → Γ` carries the topology of `𝔻(K)`: `incl` is a topological embedding
  (`isEmbedding_incl`), so `𝔻(K)` has the subspace topology of `𝓔`. This is part of what an
  extension of topological groups means in (3.1). Kaletha's definition of `B(G)` restricts
  cocycles of `𝓔` to continuous homomorphisms `𝔻(K) → G(K)`, and continuity there refers to the
  topology of `𝔻(K)`. Continuity and injectivity of `incl` alone do not give this. They also hold
  when `𝓔` carries the topology pulled back from `Γ` along `proj`, and then the kernel is
  indiscrete. In that topology every locally constant cocycle is constant on `𝔻(K)`, so `B(G)_bas`
  would contain no basic class with a nontrivial Newton point, already for `G = 𝔾_m`. With the
  embedding, a continuous section `s` of `proj` gives the continuous coordinate
  `w ↦ incl⁻¹(w · s(proj w)⁻¹)` on `𝓔`, so `𝓔 ≅ 𝔻(K) × Γ` as topological spaces. The fields
  `continuous_incl` and `injective_incl` are implied by `isEmbedding_incl` and are kept as they
  are.

## The homomorphism `φ : u → 𝔻`

`phiToD` is Kaletha's `φ ∈ Hom_F(u, 𝔻)`, characterized in the source by sending `-1 ∈ H²(Γ, u)` to
the distinguished class, and computed in Lemma 3.1: at the level `E` it is the composite
`Res_{E/F} μ_{[E:F]} → μ_{[E:F]}`, `f ↦ (∏_{τ ∈ Γ_{E/F}} f(τ))⁻¹` (that is, `-N_{E/F}`), descended to
`u_{E/F,[E:F]}` (`Level.ofSubgroup N`) and composed with `u → u_{E/F,[E:F]}`. In terms of
`Langlands.Endoscopy.Rigid.Gerbe` it is the inverse of `levelCharacter (Level.ofSubgroup N) 1`. The
file proves that the components are compatible with the transition maps of `𝔻`: the transition
map (3.2) of `u` raises the character `∏ f(τ)` to the power `[N : N']`
(`levelCharacter_transitionU`, a fibrewise product).

`IsPushoutMap W 𝓔 f` says that the continuous homomorphism `f : W → 𝓔` restricts to `φ` on `u` and
lies over `Γ`: `𝓔` is realized as the push-out of `W` along `φ` (diagram (3.13)).

## `B(G)_bas` and the comparison map

- `IsBasicCocycle 𝓔 c z`: a locally constant cocycle `z` of `𝓔` in `G(K)` whose restriction to `𝔻`
  is an algebraic homomorphism `𝔻 → Z(G)`, here `c : C → G` the centre. An algebraic homomorphism
  `𝔻 → Z(G)` factors through some level `𝔾_m` and through the connected centre, so it is
  `x ↦ c(λ(x_E))` for a level `E` and a cocharacter `λ` of `C_K` (`cocharacterEvalHom`).
- `BasicH1 𝓔 c` is `B(G)_bas`: basic cocycles modulo `G(K)`-coboundaries (Kaletha's §3.1
  presentation of Kottwitz's set; the source remarks that it does not depend on the choice of `𝓔`
  up to a unique isomorphism).
- `comparisonCocycle` and `comparisonMap hf c` give Kaletha's comparison map (3.14)
  `B(G)_bas → H¹(u → W, Z(G) → G)`, composition of cocycles with the push-out map `W → 𝓔`. The
  restriction of `z ∘ f` to `u` is `x ↦ c(λ(φ(x)_E))`, an algebraic homomorphism `u → Z(G)` that
  factors through `u_{E/F,[E:F]}`; with `Z = Z(G)(K)`, `H¹(u → W, Z(G) → G)` is the union of the
  `H¹(u → W, Z_n → G)` over the finite central subgroups, as in the source.

The comparisons of the source after (3.14), Propositions 3.2 and 3.3 (the torus case
`y ↦ y − N^⋄(y)` and its dual) and §4 (the local Langlands correspondences and normalized transfer
factors), are not stated in this file.
