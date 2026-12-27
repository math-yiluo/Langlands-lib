# A common object of `𝒯` for two admissible choices

Module `Langlands.Endoscopy.Rigid.ChoiceCommonObject`.

## Source and purpose

In the proof of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 5.6, the factor (5.1) at two points `δ₁`, `δ₂` with tori `S₁`, `S₂` is compared in one
object of Kaletha's category `𝒯` receiving both objects `[Z → S₁]` and `[Z → S₂]`. The module
`Langlands.Endoscopy.Rigid.CommonTorsionObject` builds such an object
(`exists_commonTorsionObject`) from a comparison `φ : S₂_K → S₁_K` and several inputs; the module
`Langlands.Endoscopy.Rigid.ChoiceCommonTorsion` and the theorem `galoisTwist_condition` (module
`Langlands.Endoscopy.Rigid.CommonTorsionTwist`) supply these inputs when `φ` comes from two
admissible choices. This module puts them together. It is a derived lemma, not a numbered
statement of the source.

## Setting and notation

- `F` is a non-archimedean local field of characteristic zero, `K` a separable closure that is
  algebraically closed, `G` a group over `F` with `G_K` connected reductive, and
  `XH = [H → H̄]` a reductive object with `H` smooth; base change to `K` is written with a
  subscript `K`.
- `c`, `c'` are admissible choices (`IsQuasiSplitChoice`) for the quasi-split transfer data
  (`Weil.IsQuasiSplitTransferData`), with embeddings `f : T_H → T`, `f' : T'_H → T'` that are
  isomorphisms. The isomorphisms `e`, `e'` (resp. `e_H`, `e'_H`) of the pinned torus of `G`
  (resp. `H`) onto `T_K`, `T'_K` (resp. `T_{H,K}`, `T'_{H,K}`) are conjugation by `h`, `h'`
  (resp. `h_H`, `h'_H`) through the inclusions (`IsConjugatingIso`), and
  `y ≫ e_H ≫ f_K = ℓ(y) ≫ e`, `y ≫ e'_H ≫ f'_K = ℓ(y) ≫ e'` on cocharacters of the pinned torus of
  `H`.
- `X₁`, `X₂` are valid objects of `𝒯` with maps `i_{Sᵢ} : Sᵢ → G` injective on `K`-points and
  `z_{Xᵢ} ≫ i_{Sᵢ} = ζᵢ ≫ z` for a central `z : Z → G` and isomorphisms `ζᵢ : Z_{Xᵢ} ≅ Z`. The
  isomorphisms `φ₁ : T ≅ S₁`, `φ₂ : T' ≅ S₂` over `F` satisfy `i_{Sᵢ}(φᵢ t) = yᵢ⁻¹ i(t) yᵢ` on
  `K`-points, and `φ = φ₂⁻¹_K ≫ e'⁻¹ ≫ e ≫ φ₁_K : S₂_K → S₁_K`.
- `j̄ᵢ : S̄ᵢ → H̄` satisfy `(f ≫ φ₁ ≫ q₁) ≫ j̄₁ = i_H ≫ q_H` and the same for `c'`, `φ₂`, `j̄₂`;
  `ṡ₁`, `ṡ₂` are the images of `ṡ ∈ [Ĥ̄]⁺` for `j̄₁`, `j̄₂` (`IsTransportedRefinement`), and
  `ṡ₁(q₁_* λ) = s_T(λ ≫ φ₁⁻¹_K)` for all cocharacters `λ` of `S₁_K`, where `s_T` is the element
  of the choice `c`.

## Contents

- `exists_commonTorsionObject_of_choices`: there are a torus `V`, a homomorphism
  `p : S₁ × S₂ → V`, an integer `N > 0`, morphisms `(inl ≫ p, f̄₁, g₁) : X₁ → [V[N] → V]` and
  `(inr ≫ p, f̄₂, g₂) : X₂ → [V[N] → V]` of `𝒯` (`torusTorsionObject V N`), a homomorphism
  `ρ : V_K → S₁_K` with `p_K ≫ ρ = (s₁, s₂) ↦ s₁ · φ(s₂)`, and an element `ṡ'` of `[V̂]⁺` for
  `[V[N] → V]` such that `p(x₁) p(x₂) = 1` for every pair in `centralPointPairs K i_{S₁} i_{S₂}`,
  `ṡᵢ = ṡ' ∘ (f̄ᵢ)_*`, and `ṡ'(q'_* λ) = s_T(λ ≫ ρ ≫ φ₁⁻¹_K)` for every cocharacter `λ` of
  `V_K`.

## Proof

`exists_quotientIso_comparison` gives `φ̄ : S̄₂_K ≅ S̄₁_K` with `q₂_K ≫ φ̄ = φ ≫ q₁_K`. The theorem
`exists_commonTorsionObject` is applied to `φ`, the set `centralPointPairs K i_{S₁} i_{S₂}`, `φ̄`,
`ṡ₁` and `ṡ₂`, with inputs:

- Galois stability of the set: `centralPointPairs_smul`;
- `x₁ · φ(x₂) = 1` on the set: `centralPointPairs_comparison`;
- `ṡ₂ = ṡ₁ ∘ φ̄_*`: `transportedRefinement_quotient_comparison`;
- the Galois-twist condition: `galoisTwist_condition`, whose set of points has central second
  components by the definition of `centralPointPairs`.

All of the conclusion is that of `exists_commonTorsionObject` except the last identity, which is
`ṡ'(q'_* λ) = ṡ₁(q₁_*(λ ≫ ρ))` from that theorem, rewritten by the hypothesis on `ṡ₁`.
