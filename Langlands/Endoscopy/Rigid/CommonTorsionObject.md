# A common torsion object for two objects of `𝒯`

Module `Langlands.Endoscopy.Rigid.CommonTorsionObject`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion), pp. 604–606. There the elements `ṡ_{γ₁,δ₁}` and `ṡ_{γ₂,δ₂}`
attached to two maximal tori `S₁`, `S₂` are compared inside a common object of `𝒯` that both tori
map to. This module builds such an object: the object `[V[N] → V]` of the quotient `V` of
`S₁ × S₂` by a set of pairs of points, together with one dual element of it that restricts to the
two given ones. The construction is derived for the Library's proof and is not a numbered statement
of the source. The source argues differently, by enlarging the finite subgroup `Z`.

## Setting

`F` is a field and `K` a field extension of `F`. From `productLift_galoisDifference_eq_one` on, `K`
is a separable closure of `F` (`IsSepClosure F K`). The main result also assumes that `F` has
characteristic `0`. Notation as in `Langlands.Endoscopy.Rigid.TorsionDualElement`:

- `X₁ = [Z₁ → S₁]` and `X₂ = [Z₂ → S₂]` are objects of `𝒯` (`TorusObject F`), valid over `K`,
  with quotient maps `q_i : S_i → S̄_i`;
- `S_K = baseChanged F K S` is a base change, `f_K` the base change of a homomorphism `f`, and
  `X_*(S_K) = Ylat F K S`;
- `σ ν = LocalDuality.torusAction F K S σ ν` is the Galois action on cocharacters;
- `[Ŝ̄]⁺ = TorusDualPlus X` is the group of homomorphisms `Ȳ_+ → ℂˣ`, where
  `Ȳ_+ = X_*(S̄_K)/I X_*(S_K)` (`YbarPlus.mk q` is the class map).

The product `S₁ × S₂` is `CommGroupScheme.prod`, with factor inclusions `inl`, `inr` and
projections `pr₁ = prodFst`, `pr₂ = prodSnd`. For pairs of `K`-points `(x₁, x₂)` the point
`x₁ x₂ = inl(x₁) · inr(x₂)` of the product is the one used in `productPointSet`. A `K`-point `x`
of `S` is read as a rational point of `S_K` through `(basePointsEquiv F K S).symm`.

## Contents

- `baseChange_prodFst_productPoint`, `baseChange_prodSnd_productPoint`: `(pr₁)_K` and `(pr₂)_K`
  send the point `x₁ x₂` to `x₁` and to `x₂`. Proof: both sides are compared after
  `basePointsEquiv`, where the maps are the compositions `inl ≫ pr₁ = 1`, `inr ≫ pr₁ = 0`,
  `inl ≫ pr₂ = 0` and `inr ≫ pr₂ = 1` applied to points.
- `productLift_productPoint`: for a homomorphism `φ : S₂_K → S₁_K` over `K`, the homomorphism
  `(pr₁)_K + (pr₂)_K ≫ φ`, which is `(s₁, s₂) ↦ s₁ · φ(s₂)`, sends `x₁ x₂` to `x₁ · φ(x₂)`. A sum
  of homomorphisms acts on points by the product of the values (`comp_groupHom_add`).
- `baseChange_prodInl_comp_productLift`, `baseChange_prodInr_comp_productLift`: `inl_K` followed by
  `(pr₁)_K + (pr₂)_K ≫ φ` is the identity, and `inr_K` followed by it is `φ`.
- `productLift_galoisDifference_eq_one`: the Galois condition needed by `exists_torsionDualElement`.
  Its statement and proof are below.
- `exists_commonTorsionObject` (main result): stated below; its proof assembles the previous
  results.

## Galois differences through `ρ` (`productLift_galoisDifference_eq_one`)

Hypotheses. `X₁` is a valid object of `𝒯` and `S₂` a torus. `φ : S₂_K → S₁_K` is a homomorphism
over `K`, and `P` is a set of pairs of `K`-points of `S₁` and `S₂`. Let `L ⊆ X^*((S₁ × S₂)_K)` be
the characters trivial on the points `x₁ x₂` with `(x₁, x₂) ∈ P` (`pointAnnihilator` of
`productPointSet`). `p : S₁ × S₂ → V` is a homomorphism and `e : Hom(L, ℤ) ≃ X_*(V_K)` an
isomorphism with `p_*(ν) = e(χ ↦ ⟨χ, ν⟩)`. `ρ : V_K → S₁_K` satisfies
`p_K ≫ ρ = (pr₁)_K + (pr₂)_K ≫ φ`, and `ṡ₁ ∈ [Ŝ̄₁]⁺`. Hypothesis `hgal`: for every `σ`, every
`ν₂ ∈ X_*(S₂_K)`, every integer `k ≠ 0` and every `x ∈ X_*(S₁_K)`, the value of `ṡ₁` at the class
of `(q₁)_* x` is `1`, provided that

- `k` divides `⟨ψ, ν₂⟩` for every character `ψ` of `S₂_K` trivial on the second components of
  the pairs in `P`, and
- `k x = (σ ν₂) ≫ φ - σ(ν₂ ≫ φ)`.

Conclusion. `ṡ₁` is trivial on the class of `(σ μ - μ) ≫ ρ ≫ q₁_K` for every `σ` and every
cocharacter `μ` of `V_K`.

Proof.

1. By `exists_characterRestriction_eq_zsmul` there is `k ≠ 0` such that `k f` is a restriction
   `χ ↦ ⟨χ, ν⟩` for every `f ∈ Hom(L, ℤ)`.
2. `g = (inl ≫ p)_K` satisfies `g ≫ ρ = 1`. Write `μ = μ' + (μ ≫ ρ) ≫ g`. Then `μ' ≫ ρ = 0`.
3. `g` is the base change of a homomorphism over `F`, so it commutes with the Galois action
   (`cocharacterLattice.galoisRepresentation_postcompose`). Therefore
   `(σ μ - μ) ≫ ρ ≫ q₁_K = (σ μ') ≫ ρ ≫ q₁_K + (σ (q₁)_* y - (q₁)_* y)` with `y = μ ≫ ρ`. The second
   summand is a generator of the augmentation image, so its class in `Ȳ₁_+` is `0`. It remains to
   show that `ṡ₁` is trivial on the class of `(q₁)_* x` for `x = (σ μ') ≫ ρ`.
4. By step 1 applied to `e⁻¹(μ')` there is `ν ∈ X_*((S₁ × S₂)_K)` with `p_* ν = k μ'`. Put
   `ν₁ = ν ≫ (pr₁)_K` and `ν₂ = ν ≫ (pr₂)_K`. From `ν ≫ p_K ≫ ρ = k (μ' ≫ ρ) = 0` one gets
   `ν₁ = -(ν₂ ≫ φ)`.
5. Divisibility: if `ψ` is trivial on the second components of `P`, then `(pr₂)_K ≫ ψ` lies in `L`
   (`baseChange_prodSnd_productPoint`, `rationalCharacterEval_comp_baseChange`). Hence
   `⟨ψ, ν₂⟩ = ⟨(pr₂)_K ≫ ψ, ν⟩ = k · e⁻¹(μ')((pr₂)_K ≫ ψ)`.
6. Multiple: `k x = σ(p_* ν) ≫ ρ = (σ ν) ≫ p_K ≫ ρ = σ(ν₁) + (σ ν₂) ≫ φ`, because `p`, `pr₁` and
   `pr₂` commute with the Galois action. By step 4 this equals `(σ ν₂) ≫ φ - σ(ν₂ ≫ φ)`.
   Hypothesis `hgal` now gives the claim.

## Main result (`exists_commonTorsionObject`)

Hypotheses.

- `X₁` and `X₂` are valid objects of `𝒯`, and `φ : S₂_K → S₁_K` is a homomorphism over `K`.
- `P` is a set of pairs of `K`-points, stable under `σ` acting on both components, with
  `x₁ · φ(x₂) = 1` in `S₁(K)` for every `(x₁, x₂) ∈ P` (hypothesis `hPφ`).
- `φ̄ : S̄₂_K → S̄₁_K` satisfies `q₂_K ≫ φ̄ = φ ≫ q₁_K`.
- `ṡ₁ ∈ [Ŝ̄₁]⁺` and `ṡ₂ ∈ [Ŝ̄₂]⁺` satisfy `ṡ₂(ν) = ṡ₁(ν ≫ φ̄)` on `X_*(S̄₂_K)`.
- `ṡ₁` satisfies the hypothesis `hgal` of `productLift_galoisDifference_eq_one`.

Conclusion. There exist:

- a torus `V` and a homomorphism `p : S₁ × S₂ → V` with `p(inl x₁) · p(inr x₂) = 1` for
  `(x₁, x₂) ∈ P`;
- an integer `N > 0`;
- morphisms `f̄₁ : S̄₁ → V`, `g₁ : Z₁ → V[N]`, `f̄₂ : S̄₂ → V`, `g₂ : Z₂ → V[N]` with
  `z_i ≫ f_i = g_i ≫ ι` and `q_i ≫ f̄_i = f_i ≫ N` for `f₁ = inl ≫ p` and `f₂ = inr ≫ p`. These make
  `(f_i, f̄_i, g_i)` morphisms `X_i → torusTorsionObject V N` of `𝒯`;
- a homomorphism `ρ : V_K → S₁_K` over `K` with `p_K ≫ ρ = (pr₁)_K + (pr₂)_K ≫ φ`;
- an element `ṡ' ∈ [V̂]⁺` for `torusTorsionObject V N` with `ṡ₁(ν) = ṡ'((f̄₁)_* ν)`,
  `ṡ₂(ν) = ṡ'((f̄₂)_* ν)` and `ṡ'(N λ) = ṡ₁(λ ≫ ρ ≫ q₁_K)`.

Proof.

1. `V`, `p` and `e` come from `exists_productQuotient` applied to `P`.
2. `N = n₁ n₂` for exponents `n_i` of `Z_i` (`TorusObject.IsValid.exponent`). The morphisms
   `(f̄_i, g_i)` come from `exists_torusTorsionObject_hom`.
3. `ρ` comes from `exists_baseChange_lift_of_pointQuotient`. Its hypothesis is that
   `(pr₁)_K + (pr₂)_K ≫ φ` kills the points `x₁ x₂`; by `productLift_productPoint` this is `hPφ`.
4. `(inl ≫ p)_K ≫ ρ = 1` and `(inr ≫ p)_K ≫ ρ = φ` by the two composition lemmas. Hence
   `(inr ≫ p)_K ≫ ρ ≫ q₁_K = φ ≫ q₁_K = q₂_K ≫ φ̄`.
5. `ṡ'` comes from `exists_torsionDualElement`, whose Galois hypothesis is
   `productLift_galoisDifference_eq_one`.
