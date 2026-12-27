# A dual element on the torsion object of a common quotient torus

Module `Langlands.Endoscopy.Rigid.TorsionDualElement`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion), pp. 604–606: the elements `ṡ_{γ₁,δ₁}` and `ṡ_{γ₂,δ₂}` attached
to two maximal tori are compared through one element of the dual of a common torus that both tori
map to. The module constructs such an element when the common target is the object
`[V[N] → V]` of `𝒯` (`torusTorsionObject V N`, quotient map multiplication by `N`). It is a
derived lemma; it is not a numbered statement of the source. The construction (an `N`-th root of
`ṡ₁`, composed with a homomorphism `ρ : V_K → S₁_K`) is the one used in the Library's proof; the
source argues differently, by enlarging the finite subgroup `Z`.

## Setting

`F` is a field of characteristic `0` and `K` a separable closure of `F` (`IsSepClosure F K`).
`X₁`, `X₂` are objects of `𝒯` (`TorusObject F`: a finite subgroup `z : Z → S` of a torus and a
quotient map `q : S → S̄`), valid over `K` (`TorusObject.IsValid`). `V` is a commutative group
scheme over `F` and `N > 0`. For a torus `S`, `X_*(S_K) = Ylat F K S` is the cocharacter lattice of
the base change `S_K`, `q_K` is the base change of `q`, `latticeMap f` is the map of cocharacter
lattices induced by `f`, `LocalDuality.torusAction F K V σ` is the action of `σ ∈ Aut(K/F)` on
`X_*(V_K)`, `Ȳ_+ = X_*(S̄_K)/I X_*(S_K)` (`YbarPlus q`, class map `YbarPlus.mk q`), and
`[Ŝ̄]⁺ = TorusDualPlus X` is the group of homomorphisms `Ȳ_+ → ℂˣ`.

## Contents

- `baseChange_comp_eq_zsmul_of_comp`: let `X` be a valid object of `𝒯`, `Y` a torus,
  `f : S → V` and `f̄ : S̄ → V` homomorphisms with `q ≫ f̄ = f ≫ N`, and `ρ : V_K → Y_K`,
  `a : S̄_K → Y_K` homomorphisms over `K` with `f_K ≫ ρ = q_K ≫ a`. Then `f̄_K ≫ ρ = N • a`.
  Proof: both sides agree after precomposition with `q_K`, and homomorphisms out of `S̄_K` are
  determined by their composites with `q_K` (`baseChange_cancel_of_surjective`, module
  `Langlands.Endoscopy.Rigid.QuotientTorusDescent`), as `q` is surjective on `K`-points.
- `exists_torsionDualElement` (main result): let `X₁`, `X₂` be valid objects of `𝒯`,
  `f_i : S_i → V`, `f̄_i : S̄_i → V` homomorphisms with `q_i ≫ f̄_i = f_i ≫ N` (the quotient map of
  `torusTorsionObject V N`), `ρ : V_K → S₁_K` with `f₁_K ≫ ρ = 1`, and `φ̄ : S̄₂_K → S̄₁_K` with
  `f₂_K ≫ ρ ≫ q₁_K = q₂_K ≫ φ̄`. Let `ṡ₁ ∈ [Ŝ̄₁]⁺`, `ṡ₂ ∈ [Ŝ̄₂]⁺` satisfy `ṡ₂(ν) = ṡ₁(ν ≫ φ̄)` on
  `X_*(S̄₂_K)` (hypothesis `hs₂`), and suppose that `ṡ₁` is trivial on the class of
  `(σ m - m) ≫ ρ ≫ q₁_K` for every `σ` and every cocharacter `m` of `V_K` (hypothesis `hgal`).
  Then there is `ṡ' ∈ [V̂]⁺` for the object `torusTorsionObject V N` such that
  `ṡ₁(ν) = ṡ'((f̄₁)_* ν)`, `ṡ₂(ν) = ṡ'((f̄₂)_* ν)` and `ṡ'(N λ) = ṡ₁(λ ≫ ρ ≫ q₁_K)` for all
  cocharacters `ν` of `S̄₁_K`, `S̄₂_K` and `λ` of `V_K` (all evaluated at classes in `Ȳ_+`; `N λ`
  is written `latticeMap q' λ` for the quotient map `q'` of `torusTorsionObject V N`).

## Proof of `exists_torsionDualElement`

1. Multiplication by `N` is injective on `X_*(S̄₁_K)` (`ylat_smul_injective`, `S̄₁` being a torus).
   Since `ℂˣ` is divisible, the character `ν ↦ ṡ₁(ν)` extends along it
   (`Topology.exists_complex_character_extension`): there is `χ : X_*(S̄₁_K) → ℂˣ` with
   `χ(N ν) = ṡ₁(ν)`.
2. The additive map `t(m) = χ(m ≫ ρ ≫ q₁_K)` on `X_*(V_K)` vanishes on the augmentation image of
   `q' = N`: its generators are `σ(N m) - N m = N (σ m - m)`, and
   `t(N (σ m - m)) = ṡ₁((σ m - m) ≫ ρ ≫ q₁_K) = 1` by `hgal`. So `t` descends to `ṡ'` on
   `Ȳ'_+ = X_*(V_K)/I(N X_*(V_K))`.
3. By `baseChange_comp_eq_zsmul_of_comp` applied with `a = 1`, `f̄₁_K ≫ ρ ≫ q₁_K = N • 1`, so
   `ṡ'((f̄₁)_* ν) = χ(N ν) = ṡ₁(ν)`. Applied with `a = φ̄` (using the hypothesis on `f₂`),
   `f̄₂_K ≫ ρ ≫ q₁_K = N • φ̄`, so `ṡ'((f̄₂)_* ν) = χ(N (ν ≫ φ̄)) = ṡ₁(ν ≫ φ̄) = ṡ₂(ν)`.
4. `ṡ'(N λ) = χ(N (λ ≫ ρ ≫ q₁_K)) = ṡ₁(λ ≫ ρ ≫ q₁_K)`, using that the quotient map of
   `torusTorsionObject V N` acts on cocharacters as multiplication by `N` (`latticeMap_mul`).
