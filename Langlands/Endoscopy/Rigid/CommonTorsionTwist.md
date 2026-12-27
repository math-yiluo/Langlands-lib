# The Galois-twist condition for two admissible choices

Module `Langlands.Endoscopy.Rigid.CommonTorsionTwist`.

## Source and purpose

In the proof of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 5.6, two tori `S₁`, `S₂` of `G`, each identified over `F` with the torus of an
admissible choice, are compared through the conjugating isomorphisms of the choices. The module
`Langlands.Endoscopy.Rigid.CommonTorsionObject` builds a common object of Kaletha's category `𝒯`
for two objects `X₁`, `X₂` from a homomorphism `φ : S₂_K → S₁_K`, under a triviality hypothesis
on the dual element `ṡ₁` of `X₁` (the hypothesis `hgal` of `exists_commonTorsionObject`). This
module proves that hypothesis for the comparison `φ` built from two admissible choices. It is a
derived lemma, not a numbered statement of the source.

## Setting and notation

- `F` is a field and `K` an `F`-algebra field; base change along `algebraBaseMap F K` is written
  with a subscript `K`. `basePointsEquiv F K S` identifies the `K`-points of the `F`-torus `S`
  with the rational points of `S_K`.
- For `galoisTwist_condition`, `F` is a nonarchimedean local field, `K` a separable closure,
  and the data satisfy `Weil.IsQuasiSplitTransferData`. The admissible choices `c, c'`
  (`IsQuasiSplitChoice`) have maximal tori `T = c.torus`, `T' = c'.torus` of `G`, embeddings `f = c.embedding`,
  `f' = c'.embedding`, and the element `c.sT` of the dual of `X_*(T_K)`.
- `e`, `e'` are isomorphisms of the pinned torus of `G` onto `T_K`, `T'_K`, and `eH`, `eH'`
  conjugating isomorphisms (`IsConjugatingIso`) of the pinned torus of `H` onto the tori of
  `H` of the choices, with `f_* eH = e ∘ ℓ` and `f'_* eH' = e' ∘ ℓ` on cocharacters. These are
  the data of the definition `IsSUElement`.
- `X₁`, `X₂ : TorusObject F` have tori `S₁ = X₁.S`, `S₂ = X₂.S` and quotient maps `q₁ = X₁.q`;
  `TorusDualPlus X₁` is the group of dual elements of `X₁` and `YbarPlus.mk X₁.q` the map from
  the cocharacters of `S̄₁` to its argument.
- `LocalDuality.torusAction` and `cocharacterLattice.galoisRepresentation` are the Galois action
  on cocharacters.

## Contents

- `basePointsEquiv_symm_affinePointsTarget`: for a homomorphism `g : S → S'` of commutative group
  schemes over `F` and `y ∈ S(K)`, the rational point of `S'_K` corresponding to `g(y)` is the
  image under `g_K` of the rational point of `S_K` corresponding to `y`.
- `galoisTwist_condition`: let `K` be algebraically closed, `H` smooth, `G_K` connected reductive,
  `c`, `c'` admissible with `f`, `f'` isomorphisms, and `e`, `e'`, `eH`, `eH'` as above. Let
  `φ₁ : T ≅ S₁` and `φ₂ : T' ≅ S₂` be isomorphisms over `F`, `i_{S₂} : S₂ → G` with
  `i_{S₂}(φ₂ t) = y₂⁻¹ i_{T'}(t) y₂` for all `t ∈ T'(K)`, and `ṡ₁` a dual element of `X₁` with
  `ṡ₁(q₁_* λ) = c.sT(φ₁⁻¹ ∘ λ)` for every cocharacter `λ` of `S₁_K`. Let `P` be a set of pairs
  of `K`-points of `S₁` and `S₂` such that `i_{S₂}(x₂)` is central in `G(K)` for every
  `(x₁, x₂) ∈ P`. Put `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹ : S₂_K → S₁_K`. Let `σ ∈ Gal(K/F)`, `ν₂` a
  cocharacter of `S₂_K` and `k ≠ 0` an integer dividing `⟨ψ, ν₂⟩` for every character `ψ` of
  `S₂_K` that takes the value `1` at the second components of all elements of `P`. Then every
  cocharacter `x` of `S₁_K` with `k x = φ ∘ σ(ν₂) - σ(φ ∘ ν₂)` satisfies `ṡ₁(q₁_* x) = 1`.

  The conclusion, for all `σ`, `ν₂`, `k`, `x`, is the hypothesis `hgal` of
  `exists_commonTorsionObject` for `X₁`, `X₂`, `φ`, `P` and `ṡ₁`.

## Proof

`basePointsEquiv_symm_affinePointsTarget` is `GaloisPointComparison.baseChangeCoeffEquiv_map`.

`galoisTwist_condition`:

1. By hypothesis, `ṡ₁(q₁_* x) = c.sT(x')` with `x' = φ₁⁻¹ ∘ x`. Let `ν = φ₂⁻¹ ∘ ν₂`, a
   cocharacter of `T'_K`, and `b = (f'_K)⁻¹ ∘ ν`, so that `f'_* b = ν`. The result is
   `sT_eq_one_of_galoisTwist_of_dvd_roots` (module
   `Langlands.Endoscopy.TransferFactor.GaloisTwistRootDivisibility`) for `c`, `c'`, `σ`, `b`, `k`
   and `x'`; its two hypotheses are checked in steps 2 and 3.
2. Divisibility by the roots of `T'`. Let `χ` be a root of `T'_K` in `G_K`. By
   `latticePairing_comp_hom`, `⟨χ, ν⟩ = ⟨χ ∘ φ₂⁻¹, ν₂⟩`, so it suffices that the character
   `χ ∘ φ₂⁻¹` of `S₂_K` is trivial at the second component `x₂` of each element of `P`. By
   `rationalCharacterEval_comp_baseChange` and the first lemma, its value there is the value of
   `χ` at the point `t = φ₂⁻¹(x₂)` of `T'(K)`. Since `φ₂(t) = x₂`
   (`affinePointsTarget_inv_hom`), the hypothesis on `i_{S₂}` gives
   `i_{T'}(t) = y₂ i_{S₂}(x₂) y₂⁻¹ = i_{S₂}(x₂)`, which is central in `G(K)`. Then
   `rationalCharacterEval_root_eq_one_of_mem_center` (module
   `Langlands.Endoscopy.Rigid.CentralTorusRoots`) gives `χ(t) = 1`.
3. The Galois difference. Composing `k x = φ ∘ σ(ν₂) - σ(φ ∘ ν₂)` with `φ₁⁻¹` and using that the
   Galois action commutes with composition by the base changes of `φ₁⁻¹` and `φ₂⁻¹`
   (`galoisRepresentation_postcompose`) gives
   `k x' = e ∘ e'⁻¹ ∘ σ(ν) - σ(e ∘ e'⁻¹ ∘ ν)`, with `ν = f'_* b`, which is the remaining
   hypothesis.
