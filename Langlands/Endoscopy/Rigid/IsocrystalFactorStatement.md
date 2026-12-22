# Statement: the normalized factors of rigid and of extended pure inner twists

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`, SHA-256
`067aa7999a96980da07ebf90ab5cf7b30819a34235460c0818ad6d96dae2cfb3`): §4.1, formulas (4.1) and
(4.4); §4.2, the homomorphism (4.7) and the equality of transfer factors claimed and proved on
arXiv pp. 15–16; Proposition 3.3 (arXiv pp. 9–11). The factor (4.4) is the factor (5.10) of
T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), 559–632. The
notions are those of `Langlands.Endoscopy.Rigid.IsocrystalFactor` (extended pure inner twists, the
factor (4.1), the relation (4.7)), `Langlands.Endoscopy.Rigid.TransferFactor` (the factor (5.10),
`IsRigidFactorValue'`), `Langlands.Endoscopy.Rigid.Isocrystal` and
`Langlands.Endoscopy.Rigid.IsocrystalTorus` (`𝓔`, `B(G)_bas`, the push-out map `W → 𝓔`, Kottwitz's
map for tori). The file states the result and does not prove it.

## `IsocrystalFactorComparisonStatement`

Let `F` be a `p`-adic field with separable closure `K`, and `Local.invariant F K` the local
invariant of the given valuation and topology of `F`. Let `W` be the canonical extension
(`UExtension.IsCanonical`) and `iotaT` a family with the properties of Theorem 4.8 of Kaletha 2016
(`IsKalethaTorusFamily`). Let `𝓔` be a distinguished extension (`DExtension.IsDistinguished`),
`f : W → 𝓔` a push-out map (`IsPushoutMap`, Kaletha's diagram (3.13)) and `kappa` a family with the
properties of Kottwitz's isomorphism `X_*(S) → B(S)` (`IsKottwitzTorusFamily`).

Let `G` be the group of `XG = [Z → G]` and `(H, 𝓗, ṡ, η)` a refined endoscopic datum for
`[Z → G]` refining a standard endoscopic datum `D` (`IsRefinedEndoscopicDatum`, with `ṡ ∈ Z(Ĥ̄)⁺`).
Let `cG : C → G` be the centre of `G` (`IsSchemeTheoreticCenter`). It is assumed to be a torus
(`IsTorus`), i.e. `G` has connected centre. Let `cH : C → H` be the canonical embedding of the
centre of `G` into the centre of `H`: it is central (`GroupScheme.IsCentral`), and every admissible
embedding of maximal tori carries the copy of `C` in the torus of `H` to the copy of `C` in the
torus of `G` (`IsCanonicalCenterEmbedding`). Let `s ∈ Z(Ĥ)^Γ` (`IsGaloisFixedCenter`) be related
to `ṡ` by (4.7) (`IsIsocrystalImage`).

Let `(ψ, x_iso) : G → G'` be an extended pure inner twist (`IsExtendedPureInnerTwist`) and
`t = (ψ, x_rig)` a rigid inner twist realized by `Z` (`RigidInnerTwist`) with
`x_rig(w) = x_iso(f(w))`. Then for every function `Δ : H(F) → G(F) → ℂ`, every `γ ∈ H(F)` and
`δ' ∈ G'(F)`, every value `v` of the factor (4.4) = (5.10) of `t` and `ṡ` at `(γ, δ')`
(`IsRigidFactorValue'`) is a value of the factor (4.1) of `(ψ, x_iso)` and `s` at `(γ, δ')`
(`IsIsocrystalFactorValue`).

With `Δ = Δ'_w` the Whittaker-normalized factor this is Kaletha's equality

  `Δ'[w, ė_rig, z, (ψ, x_rig)](γ₁, δ') = Δ'[w, e_iso, z, (ψ, x_iso)](γ₁, δ')`

of §4.2, in the form "the same choices give the same value". Kaletha proves it as the identity
`⟨inv[x_iso](δ, δ'), s_iso⟩ = ⟨inv[x_rig](δ, δ'), ṡ_rig⟩` of the two pairings.

### Scope

* The centre of `G` is assumed connected. Kaletha's §4 does not assume this. He describes
  `Ĝ̄ = Ĝ_sc × Ĉ_∞` through the finite subgroups `Z_n ⊆ Z(G)` (preimages of
  `(Z(G)/Z(G_der))[n]`). With connected centre, the restriction of a basic cocycle to `𝔻` is given
  by a cocharacter of the torus `C` (`IsBasicCocycle`).
* Kaletha's `x_rig` is a class of `H¹(u → W, Z(G) → G)`, the colimit over the finite central
  subgroups. Here `t` is realized by the finite subgroup `Z` of `XG`, so the hypothesis
  `x_rig = x_iso ∘ f` requires that the restriction of `x_iso ∘ f` to `u` takes values in `Z`.
  Such a `Z` exists for every `x_iso`. The restriction is `u ↦ cG(λ(φ(u)_E))` for a cocharacter
  `λ` of `C` and a level `E`, with values in the finite group `cG(λ(μ_{[E:F]}))`.
* `s` and `ṡ` are related by (4.7) only as far as the level `H̄ = H/Z` sees it, and only on
  cocharacters with Newton point along the centre of `G` (see `IsIsocrystalImage`).
* In Kaletha the map `cH` is the canonical embedding `Z(G) → Z(H)`, so it is central by
  construction. `IsCanonicalCenterEmbedding` alone does not give this: it constrains `cH` only
  through maximal tori that `cH` already factors through. `IsIsocrystalImage` likewise relates `s`
  and `ṡ` only on such tori. The hypothesis `GroupScheme.IsCentral cH` makes `cH` factor through
  every maximal torus of `H`, in particular through the torus of `H` attached to `γ`.

### Not stated here

* The converse: that every value of (4.1) is a value of (5.10). That would need a torus object
  `[Z_S → S]` built from the torus `S` of a value of (4.1).
* That the values of (4.1) do not depend on the choices.
* Proposition 3.3 itself, the translation of the comparison map (3.14) for `G` under the
  dualities (3.6) and (3.12). It needs Kottwitz's duality `B(G)_bas ≅ X^*(Z(Ĝ)^Γ)` (3.6) and the
  pro-finite duality (3.12). Only its torus case is used, through `TorusComparisonStatement`.
* Lemma 4.1 (the bijection (4.8)) and the character identities (4.3), (4.6), (4.9) of the local
  Langlands correspondences `LLC_iso` and `LLC_rig`.

## Proof idea

Kaletha's argument (arXiv pp. 15–16), with the data of the definitions:

1. A value of (5.10) comes with `δ ∈ G(F)`, `g ∈ G(K)` with `ψ(g δ g⁻¹) = δ'` (the field `conj` of
   `StableConjugate`), and a torus object `XS = [Z_S → S]` with maximal torus `iS : S → G`. It
   also comes with an admissible isomorphism `f_H : S_H → S`, the isomorphism
   `κ : S(K) → G(K)_δ` and `c ∈ H¹(u → W, Z_S → S)` with `κ_*(c) = inv(δ, δ')`. Finally there are
   `j̄ : S̄ → H̄` and `ṡ_S` (`IsTransportedRefinement`), with `b = ⟨c, ṡ_S⟩`.
2. Keep `δ`, `g`, `S`, `iS`, `f_H` and `κ`, and set `z_S(e) = κ⁻¹(g⁻¹ x_iso(e) σ_e(g))`. The
   element `g⁻¹ x_iso(e) σ_e(g)` centralizes `δ`, because `Ad(x_iso(e)) = ψ⁻¹ σ_e(ψ)` and `δ'` is
   rational. On `𝔻` the cocycle `x_iso` is `cG ∘ λ` at some level, with values central, so
   `z_S = cS ∘ λ` there, where `cS : C → S` with `cS ≫ iS = cG` (the centre lies in every maximal
   torus). Hence `z_S` is a basic cocycle, and its class is `inv[x_iso](δ, δ')`.
3. Kottwitz's isomorphism is surjective (`KottwitzTorusStatement`), which gives `y ∈ X_*(S)` with
   `kappa_S(y) = [z_S]`. The Newton property of `IsKottwitzTorusFamily` compares `N_{E/F}(y)` with
   `cS_*(λ)` and gives `k N_{E/F}(y) = cS_*(μ)` with `k ≠ 0`. Since the restriction of
   `x_rig = x_iso ∘ f` to `u` takes values in `Z`, `ȳ = y - N^⋄(y)` lies in `X_*(S̄)`.
4. The cocycle `z_S ∘ f` represents the image of `[z_S]` under the comparison map (3.14)
   (`comparisonMap`). By `TorusComparisonStatement` (Proposition 3.2) this image is the image of
   `ι(ȳ)` in `H¹(u → W, S → S)`. The cocycle `κ⁻¹(g⁻¹ x_rig σ(g)) = z_S ∘ f` also represents a
   class `c' ∈ H¹(u → W, Z_S → S)` with `κ_*(c') = inv(δ, δ')`. Since `κ` is a Galois-equivariant
   bijection, `c' = c`. The map `H¹(u → W, Z_S → S) → H¹(u → W, S → S)` is injective, by Kaletha's
   description of both sides through `X_*(S̄)` and its colimit over the finite subgroups.
   Hence `c = ι(ȳ)`, and `⟨c, ṡ_S⟩ = ṡ_S(ȳ)` (`torusPairing`).
5. Transport `S` to `H` by `iT = f_H⁻¹ ≫ iH`, with `ζ_T = ζ_S ≪≫ ζ` and `cT = cS`. The required
   compatibilities `XS.z ≫ iT = ζ_T.hom ≫ XH.z` and `cS ≫ iT = cH` are the canonical embeddings of
   `Z` and `C` into `H` (`IsRefinedEndoscopicDatum`, `IsCanonicalCenterEmbedding`), since the
   central subgroups lie in the maximal tori. For `C`: since `cH` is central
   (`GroupScheme.IsCentral`), it factors as `cTH ≫ iH` through the maximal torus `iH : S_H → H`,
   and `IsCanonicalCenterEmbedding` for `f_H` gives `cTH ≫ f_H = cS`, hence
   `cS ≫ f_H⁻¹ ≫ iH = cH`. `IsIsocrystalImage` gives `s(p(y)) = ṡ(p̄(ȳ))`,
   where `p` is the projection for `jS = iT` and `p̄` the one for `j̄`. By
   `IsTransportedRefinement`, `ṡ(p̄(ȳ)) = ṡ_S(ȳ)`. The projections are unique, since the Weyl
   group acts trivially on `π₁`.
6. So `s(p(y)) = ⟨c, ṡ_S⟩`, the factor `a = Δ(γ, δ)` is unchanged, and `v = a · b` is a value of
   (4.1).
