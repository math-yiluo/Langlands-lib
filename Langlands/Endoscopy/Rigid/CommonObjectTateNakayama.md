# The Tate–Nakayama value of the comparison cocycle on a common torus

Module `Langlands.Endoscopy.Rigid.CommonObjectTateNakayama`.

## Source and purpose

In the proof of Proposition 5.6 of Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016), pp. 604–605, the choices in (5.4) allow a direct comparison on a common
torus `V`. The ratio of the two rigid classes there is the image of the relative invariant
`[B] ∈ H¹(F, U)` of Langlands–Shelstad, *On the definition of transfer factors* (1987), §3.4.

In `Langlands.Endoscopy.Rigid.LanglandsShelstadTransferProof`, the relative factor can use
embeddings different from those in the two evaluations of (5.1). For each `i`, a conjugator
`kᵢ ∈ G_sc(K)` carries the quasi-split point `δᵢ` to the image of `γᵢ` under the chosen
embedding. The cocycle `Aᵢ(σ) = kᵢ σ(kᵢ)⁻¹` represents the quasi-split invariant
`inv(γᵢ, δᵢ)` in the torus `T_{i,sc}` of the simply connected cover. Its inverse pairing gives
`dᵢ = Δ_III,1(γᵢ, δᵢ)` (§3.4). The splitting invariant `λ` enters `Δ_I` (§3.2).

This module computes the Tate–Nakayama value of the resulting class in `H¹(F, V)`,
`m_*[B] · (a₁)_*[A₁] · ((a₂)_*[A₂])⁻¹`. Here `m : U → V` induces the maps `aᵢ : T_{i,sc} → V`
by composition with `left` and `right`. The two extra terms account for the
chosen conjugators. The result is `R d₁⁻¹ d₂`, where `R` is the pairing of `[B]` with `s_U`.

## Setting and notation

- `F` is a non-archimedean local field, `K` a separable closure, and `HasTorusValue F K S κ y v`
  says that the Tate–Nakayama pairing of `y ∈ H¹(F, S)` with an `Aut(K/F)`-fixed
  `κ ∈ Ŝ` (`fixedDual (torusAction F K S)`) is `v ∈ ℂˣ`. `lcClass e he` is the class of a locally
  constant cocycle `e`, and `IsDualPullback F K f κ' κ` says that `κ'` is the pullback of `κ`
  along a homomorphism of tori `f`, i.e. `κ'(λ) = κ(f_* λ)` on cocharacters.
- For fixed `Weil.IsQuasiSplitTransferData`, `c` and `c'` are quasi-split choices
  admissible at two pairs (`IsQuasiSplitChoice`), with tori `T = c.torus`, `T' = c'.torus` and characters
  `s_T = c.sT`, `s_{T'} = c'.sT` of their cocharacter lattices over `K`. The isomorphisms
  `e : T_split ≅ T_K`, `e' : T_split ≅ T'_K` of the pinned torus of `G` and `e_H`, `e'_H` of the
  pinned torus of `H` are conjugating isomorphisms (`IsConjugatingIso`) with
  `f_* ∘ (e_H)_* = e_* ∘ ℓ` and `f'_* ∘ (e'_H)_* = e'_* ∘ ℓ` on cocharacters, where `f`, `f'`
  are the embeddings `T_H → T`, `T'_H → T'`.
- `jG` is an injective embedding of the dual torus of the pinned torus of `G` with
  `jH ∘ ℓ^* = jG`.
- `T_sc`, `T'_sc` are the preimages of `T`, `T'` in the simply connected cover
  (`choiceWithTorus a₀ c.inclusion c.isMaximal`), and `U` with maps `left`, `right` is an
  invariant quotient of `T_sc × T'_sc` by the antidiagonal centre (`IsInvariantQuotient`).

## Contents

- `hasTorusValue_lcClass_of_eq_mul_mul_inv`: let `m : U → V`, `a₁ : T₁ → V`, `a₂ : T₂ → V` be
  homomorphisms of tori along which a fixed `κ ∈ V̂` pulls back to `κ_U`, `κ₁`, `κ₂`, and let
  `B`, `A₁`, `A₂`, `e` be locally constant cocycles of `U`, `T₁`, `T₂`, `V` with
  `e(σ) = m(B(σ)) a₁(A₁(σ)) a₂(A₂(σ))⁻¹` for all `σ`. If the values of `[B]`, `[A₁]`, `[A₂]` at
  `κ_U`, `κ₁`, `κ₂` are `r`, `w₁`, `w₂`, then the value of `[e]` at `κ` is `r w₁ w₂⁻¹`.
- `sT_comp_inv_hom_eq`: in the setting above,
  `s_T(e ∘ e'⁻¹ ∘ λ) = s_{T'}(λ)` for every cocharacter `λ` of `T'_K`.
- `hasTorusValue_comparisonCocycle` (`F` of characteristic zero): let `κ_U` be a fixed element of
  `Û` that agrees with `s_{T'}` on `T'_sc` through `right` and is trivial on every cocharacter
  `μ` with `n μ = right_*(φ_sc ν) − left_*(ν)` for some `n ≠ 0`, where `φ_sc` is a map of the
  coroot lattices of `T_sc`, `T'_sc` lifting `e' ∘ e⁻¹` (the last two conditions of
  `IsSUElement`). Let `φ₁ : T ≅ S₁`, `φ₂ : T' ≅ S₂` be isomorphisms of tori, `fᵢ : Sᵢ → V` maps to a
  torus `V`, and `ρ : V_K → S₁_K` with `ρ ∘ f₁ = 1` and `ρ ∘ f₂ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹`; let `κ`
  be the fixed element of `V̂` with `κ(λ) = s_T(φ₁⁻¹ ∘ ρ ∘ λ)`. Let `m : U → V` restrict to
  `f₁ ∘ φ₁ ∘ π` on `T_sc` and to `f₂ ∘ φ₂ ∘ π'` on `T'_sc` (`π`, `π'` the maps `T_sc → T`,
  `T'_sc → T'`). If a locally constant cocycle `e_V` of `V` equals
  `m(B) (f₁ φ₁ π)(A₁) ((f₂ φ₂ π')(A₂))⁻¹` pointwise, the value of `[B]` at `κ_U` is `R`, and the
  values of `[A₁]`, `[A₂]` at the restrictions of `s_T`, `s_{T'}` to `T_sc`, `T'_sc` are `d₁⁻¹`,
  `d₂⁻¹`, then the value of `[e_V]` at `κ` is `R d₁⁻¹ d₂`.

## Proof

- `hasTorusValue_lcClass_of_eq_mul_mul_inv`: by `exists_hom_hasTorusValue_iff` the value at `κ`
  is given by a homomorphism `χ` on `H¹(F, V)`. By naturality (`hasTorusValue_torusH1Map`) the
  images of `[B]`, `[A₁]`, `[A₂]` in `H¹(F, V)` have values `r`, `w₁`, `w₂`. The class `[e]` is
  the product of these images (with the third inverted), computed on cocycles by
  `torusH1Map_lcClass_eq_mapCocycle`, `lcClass_mulCocycle_eq` and `lcClass_invCocycle_eq`, and `χ`
  is multiplicative.
- `sT_comp_inv_hom_eq`: the characters `t = s_T ∘ e_*` and `t' = s_{T'} ∘ e'_*` of the
  cocharacters of the pinned torus of `G` satisfy `t ∘ ℓ = s_T ∘ f_* ∘ (e_H)_*` and likewise for `t'`.
  By `dualTorus_transport_eq_of_isConjugatingIso` (module
  `Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan`), `jH` sends `t ∘ ℓ` and `t' ∘ ℓ`
  to `s`, so `jG t = jG t'` and `t = t'` by injectivity of `jG`. Evaluating at `e'⁻¹ ∘ λ`
  gives the claim.
- `hasTorusValue_comparisonCocycle`: `ρ ∘ f₁ = 1` shows that `κ` pulls back along `f₁ φ₁ π` to the
  restriction of `s_T`; `ρ ∘ f₂ = φ₁ e e'⁻¹ φ₂⁻¹` with `sT_comp_inv_hom_eq` shows that it pulls
  back along `f₂ φ₂ π'` to the restriction of `s_{T'}`. To see that `κ` pulls back along `m` to
  `κ_U`, `eq_of_isInvariantQuotient_of_saturation` (module
  `Langlands.Endoscopy.TransferFactor.SUElementUniqueness`) is applied with the point given by
  `exists_scTorusPoints_cocharacterEval_conj` (same module): both characters agree with `s_{T'}`
  on `T'_sc`, and the pullback of `κ` is trivial on the saturation cocharacters `μ`, because
  `n (ρ ∘ m_* μ) = ρ m_* right_* φ_sc ν − ρ m_* left_* ν = 0` and the cocharacters of the torus
  `S₁` are torsion-free (`ylat_smul_injective`). The first result then gives the value
  `R (d₁⁻¹) (d₂⁻¹)⁻¹ = R d₁⁻¹ d₂`.
