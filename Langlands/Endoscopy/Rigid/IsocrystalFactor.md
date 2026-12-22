# Normalized transfer factors for extended pure inner twists

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`, SHA-256
`067aa7999a96980da07ebf90ab5cf7b30819a34235460c0818ad6d96dae2cfb3`): §4.1,
formulas (4.1) and (4.4) (arXiv pp. 12–13), and §4.2, the homomorphism (4.7) (arXiv p. 14),
together with Proposition 3.3 (arXiv pp. 9–11), which motivates (4.7).

`F` is a local field, `K` a separable closure, `𝓔` an extension of `Γ = Gal(K/F)` by the pro-torus
`𝔻` (`DExtension`), `B(G)_bas` is `BasicH1` (basic cocycles of `𝓔` modulo coboundaries; `c : C → G`
is the centre) and `kappa` a family of maps `X_*(S) → B(S)` for tori, to be used with the
properties of Kottwitz's isomorphism (`IsKottwitzTorusFamily`). The factor `Δ : H(F) → G(F) → ℂ`
is a parameter, as for the factors (5.1) and (5.10) of `Langlands.Endoscopy.Rigid.TransferFactor`;
Kaletha inserts the Whittaker-normalized factor `Δ'_w` of Kottwitz–Shelstad. The `z`-pair is not
modelled: `H` is the endoscopic group itself.

## `IsExtendedPureInnerTwist`

An extended pure inner twist `(ψ, x) : G → G'` (Kaletha §4.1): `ψ : G_K → G'_K` an isomorphism and
`x` a basic cocycle of `𝓔` in `G(K)` whose image in `Z¹(Γ, G_ad)` is `σ ↦ ψ⁻¹ σ(ψ)`. The condition
is imposed on `K`-points, as in `RigidInnerTwist`: for `e ∈ 𝓔` with image `σ_e ∈ Γ` and
`g ∈ G(K)`, `ψ⁻¹(σ_e(ψ(σ_e⁻¹(g)))) = x(e) g x(e)⁻¹`. Kaletha writes `x_iso` for `x`.

## `IsIsocrystalFactorTerms` and `IsIsocrystalFactorValue`

The normalized factor (4.1),

  `Δ'[w, e, z, (ψ, x)](γ, δ') = Δ'_w(γ, δ) · ⟨inv[x](δ, δ'), s_{γ,δ}⟩`,

for `δ ∈ G(F)` stably conjugate to `δ'` and related to `γ`. The data of `IsIsocrystalFactorTerms`
are:

* `g ∈ G(K)` with `ψ(g δ g⁻¹) = δ'`;
* maximal tori `iS : S → G` and `iH : S_H → H` with an admissible isomorphism `f : S_H → S`
  (`IsAdmissibleEmbedding`) carrying a point `δ_H` with `iH(δ_H) = γ` to `δ`; `S` is a torus
  (`IsTorus`);
* `κ : S(K) → G(K)_δ`, the map `iS` on `K`-points, a bijection onto the centralizer of `δ`;
* a basic cocycle `z_S` of `𝓔` in `S(K)` with `κ(z_S(e)) = g⁻¹ x(e) σ_e(g)`. Its class in
  `B(S)` is Kaletha's `inv[x](δ, δ')`;
* `jS : S → H` with `f ≫ jS = iH`, and the projection `p : X_*(S) → π₁(H)` for `jS`
  (`IsTorusProjection`);
* `y ∈ X_*(S)` with `kappa_S(y) = inv[x](δ, δ')`.

The element `s ∈ Z(Ĥ)` is a character of `π₁(H)`, and `s_{γ,δ} ∈ Ŝ` is `s ∘ p`. Kaletha pairs
`B(S)` with `Ŝ^Γ` by the duality (3.6), which for a torus is Kottwitz's isomorphism
`X_*(S)_Γ → B(S)` followed by evaluation. So the pairing is `b = s(p(y))`, and `a = Δ(γ, δ)`.
`IsIsocrystalFactorValue` holds for `v` when `v = a · b` for some choice of these data. The
statement that this value does not depend on the choices is not in this file.

## `IsIsocrystalImage`

The relation between `ṡ ∈ Z(Ĥ̄)⁺` (`ReductiveDualPlus`, with `H̄ = H/Z` for the finite central `Z`
of the object `XH = [Z → H]`) and `s ∈ Z(Ĥ)` (`ReductiveCenterDual`) given by Kaletha's
homomorphism (4.7),

  `(a, (b_n)_n) ↦ a_der · b_1 / N_{E/F}(b_{[E:F]})`,

where `Ĝ̄ = Ĝ_sc × Ĉ_∞` and `C` is the centre of `G`. In the proof of Proposition 3.3, Kaletha
shows that for a maximal torus `S` the dual map `Ŝ_sc × Ĉ_∞ → Ŝ` comes from
`X_*(S) → X_*(S̄)`, `y ↦ y - N^⋄(y)`, with `N^⋄ = [E : F]⁻¹ N_{E/F}` for `E` splitting `S`. That
proof uses the decomposition `X_*(S) ⊗ ℚ = X_*(S_ad) ⊗ ℚ ⊕ X_*(Z(G)) ⊗ ℚ`, in which `N^⋄(y)`
lies in the second summand.

`IsIsocrystalImage hXH cH ṡ s` imposes this through the maximal tori `iT : T → H` of `H`
containing `C` (`cT ≫ iT = cH`, where `cH : C → H` is the embedding of the centre of `G`). For
every torus object `XT = [Z_T → T]` with `ζ_T : Z_T ≅ Z` compatible with `iT` and `XH.z`,
`j̄ : T̄ → H̄` induced by `iT`, the projections `p : X_*(T) → π₁(H)` and `p̄ : X_*(T̄) → π₁(H̄)`
(`IsTorusProjection`), and `E = K^N` splitting `T`, it requires the following. Let `y ∈ X_*(T)`
have a Newton point along `C`, i.e. `k N_{E/F}(y) = cT_*(μ)` for some `μ ∈ X_*(C)` and integer
`k ≠ 0`. Let `ȳ ∈ X_*(T̄)` be `y - N^⋄(y)`, i.e. `[E : F] ȳ = q_*([E : F] y - N_{E/F}(y))`. Then
`s(p(y)) = ṡ(p̄(ȳ))`, with `p̄(ȳ)` taken modulo `I π₁(H)` (`augmentationImageRed`).

The restriction to Newton points along `C` is needed, and it matches the use of (4.7). The
invariants `inv[x](δ, δ')` are classes of basic cocycles of `S`, so their Newton points are
central in `G`, and the `y` with `kappa_S(y) = inv[x](δ, δ')` are of this kind. Without the
restriction the relation can fail. Take `G = H = GL₂`, `T` the split diagonal torus and
`y = (1, 0)`. Then `N^⋄(y) = y` and `ȳ = 0`, so the relation would give `s(p(y)) = 1`. Since
`p(y)` generates `π₁(GL₂) = ℤ`, only the trivial `s` would be related to any `ṡ`.
