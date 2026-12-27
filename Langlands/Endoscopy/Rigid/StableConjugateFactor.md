# The Langlands–Shelstad factor at a stable conjugate and the rigid pairing

Module: `Langlands.Endoscopy.Rigid.StableConjugateFactor`. The first theorem lies in the namespace
`Langlands.Endoscopy.TransferFactor`; the other two lie in `Langlands.Endoscopy.Rigid`.

Let `Δ` be a transfer factor in the sense of Langlands–Shelstad, *On the definition of transfer
factors* (Math. Ann. 278, 1987) (source id `langlands-shelstad-1987-definition-transfer-factors`),
normalized at one pair with admissible choices (`IsTransferFactorAt`). Let `δ ∈ G(F)` be the image
of a point of a maximal torus `S`, and let `δ₀ ∈ G(F)` be stably conjugate to `δ`. The module proves
`Δ(γ_H, δ₀) = Δ(γ_H, δ) ⟨inv(δ, δ₀), ṡ_S⟩⁻¹`. Here `inv(δ, δ₀)` is the invariant of the trivial rigid
inner twist (§5.1) and `⟨-, -⟩` is the pairing of Corollary 5.4 of T. Kaletha, *Rigid inner forms
of real and p-adic groups*, Ann. of Math. 184 (2016) (source id `kaletha-rigid-inner-forms-2016`).
This is the step of the proof of Proposition 5.6 of Kaletha's paper (§5.3) that compares
Kaletha's factor (5.1) for the trivial rigid inner twist with the Langlands–Shelstad factor.
Langlands–Shelstad §3.4 compute `Δ_III₁` at stable conjugates in the same way, with the
Tate–Nakayama pairing in place of the rigid pairing.

## Only `Δ_III₁` sees the point of `G`

`TransferFactor.IsTransferFactorAt.eq_mul_deltaIIIOne`: let `Δ` be normalized at `(γ_H', γ_G')`,
with choices `c'` admissible there. Let `c` be choices admissible both at `(γ_H, γ_G)` and at
`(γ_H, γ_G₀)`. Then

`Δ(γ_H, γ_G₀) = Δ(γ_H, γ_G) · Δ_III₁(γ_G₀; c) / Δ_III₁(γ_G; c)`,

where `Δ_III₁(γ; c)` is the value `deltaIIIOne` of the torus of `c` at the point `γ`. Proof: rewrite
both sides with the normalization `hΔ`. Of the factors of `Δ_0` (`deltaZero`), only `Δ_III₁`
depends on the point of `G`, so the rest cancels (`field_simp`; `Δ_III₁(γ_G; c)` is a unit).

## The refined character on the torus

`Rigid.IsTransportedRefinement.apply_mk_latticeMap_of_dualTorus`: let the endoscopic datum be
refined by `ṡ` (`IsRefinedEndoscopicDatum`), and let `ṡ_S` be transported from `ṡ` along
`j̄ : S̄ → H̄` (`IsTransportedRefinement`). Let `f : T_H → S` be an isomorphism compatible with
`j̄` and a maximal torus `T_H` of `H`, and let `e_H` identify the pinned torus of `H` with `T_H`
(`IsConjugatingIso`). Suppose `s_T` is carried to `s` by the dual torus `jH`, that is,
`jH(s_T ∘ (f ∘ e_H)_*) = s`; admissible choices satisfy this (fields `dualTorus_eq` and `sT` of
`IsQuasiSplitChoice`). Then `ṡ_S(q_* λ) = s_T(λ)` for every `λ ∈ X_*(S)`. Proof: the image of `ṡ`
in `Ĥ` is a point `p` with `jH(p) = s` (`IsRefinedEndoscopicDatum.image`). Since `jH` is injective
(`hD.endoscopic.injective`), `p` is the character `s_T ∘ (f ∘ e_H)_*`. The conclusion is then
`IsTransportedRefinement.apply_mk_latticeMap` of the module
`Langlands.Endoscopy.Rigid.TorusProjection`.

## The factor at a stable conjugate

`Rigid.transferFactor_stableConjugate`. Hypotheses:

- `inv` is the local invariant of `H²(F, K^×)`, `iotaT` is a Kaletha torus family for `inv`, and
  every level projection is surjective. `F` is a nonarchimedean local field of characteristic `0`.
- `hD`: a refined endoscopic datum `(XG, XH, ṡ)` for a standard datum `D`, with `XG` valid.
- `Δ` is a transfer factor normalized at a pair `(γ_H', γ_G')` with admissible choices `c'`.
- `c` are choices admissible at `(γ_H, δ)`, where `δ = c.imageInG` is the image in `G(F)` of the
  point `c.image` of the torus `S = c.torus`.
- `X_S = [Z_S → S]` (`TorusObject.mk Zs c.torus Sbar zs qs`) is a valid object of Kaletha's
  category `𝒯`.
- `d` is a stable conjugate of `δ` for the trivial rigid inner twist of `G`, with point `δ₀ ∈ G(F)`.
- `κ : S(K) → G(K)_δ` is a bijective Galois-equivariant homomorphism, given on points by
  `c.inclusion`, that carries `Z_S` into `Z`. The class `c_S ∈ H¹(u → W, Z_S → S)` maps under `κ`
  to the invariant `inv(δ, δ₀)` of `d`.
- `c.embedding` is an isomorphism, `c.inclusionH` is a maximal torus, and `j̄ : S̄ → H̄` is
  compatible with `c.embedding` and the maps to `S̄` and `H̄`. `ṡ_S` is transported from `ṡ` along
  `j̄`.

Conclusion: `Δ(γ_H, δ) · ⟨c_S, ṡ_S⟩⁻¹ = Δ(γ_H, δ₀)`.

Proof:

1. `c.inclusion` carries `c.image` to `δ` (`extend_imageInG` of the module
   `Langlands.Endoscopy.TransferFactor.ChoicePointNormalization`). Since `κ` is surjective, the
   centralizer of `c.image` in `G(K)` lies in `S(K)` (`centralizerLeTorus_of_surjective` of the
   module `Langlands.Endoscopy.Rigid.DeltaIIIOneReduction`).
2. The conjugator `g` of `d` satisfies `g⁻¹ δ₀ g = δ`. Hence the choices `c` are also admissible at
   `(γ_H, δ₀)` (`IsQuasiSplitChoice.of_conj` of `ChoicePointNormalization`).
3. `ṡ_S(q_* λ) = s_T(λ)` for every `λ ∈ X_*(S)`, by the previous section applied to the fields
   `dualTorus_eq` and `sT` of `hc`.
4. By the first theorem, `Δ(γ_H, δ₀) = Δ(γ_H, δ) · Δ_III₁(δ₀; c) / Δ_III₁(δ; c)`. Here
   `Δ_III₁(δ; c) = 1` (`deltaIIIOne_imageInG_eq_one` of `ChoicePointNormalization`). Also
   `Δ_III₁(δ₀; c) = ⟨c_S, ṡ_S⟩⁻¹` (`deltaIIIOne_stableConjugate` of `DeltaIIIOneReduction`, using
   step 3 and the `Δ_III₁` value supplied by step 2).
