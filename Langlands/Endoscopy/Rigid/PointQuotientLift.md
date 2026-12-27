# Homomorphisms over `K` out of the torus cut out by a lattice of characters

Module `Langlands.Endoscopy.Rigid.PointQuotientLift`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion), pp. 604–606, compares two maximal tori through a common torus
that both map to. The Library's proof builds that common torus as the quotient of a product of
tori by a set of points (`exists_pointQuotient`, `exists_productQuotient`). This module records the
universal property of such a quotient over `K` and a finite-index statement about its cocharacter
lattice. Both are standard facts about tori, derived here for that proof; neither is a numbered
statement of the source.

## Setting

`F` is a field and `K` a field extension of `F`. From the second theorem on, `K` is a separable
closure of `F` (`IsSepClosure F K`). `B`, `V`, `Y` are commutative group schemes over `F` and tori
(`IsTorus`). For such `B`:

- `B_K = baseChanged F K B` is the base change, `p_K` the base change of a homomorphism `p`
  (`(CommGroupScheme.baseChange (algebraBaseMap F K)).map p`);
- `X^*(B_K) = characterLattice (baseChanged F K B)` and `X_*(B_K) = Ylat F K B` are the character
  and cocharacter lattices, with pairing `⟨χ, ν⟩ = latticePairing`, and `latticeMap p` is the map
  of cocharacter lattices induced by `p`;
- for a submodule `L ⊆ X^*(B_K)`, `characterRestriction B L ν ∈ Hom(L, ℤ)` is `χ ↦ ⟨χ, ν⟩`;
- for a set `A ⊆ B(K)`, `pointAnnihilator B A ⊆ X^*(B_K)` is the submodule of characters trivial
  on `A`.

The torus `V` attached to `L` (module `Langlands.Endoscopy.Rigid.CharacterQuotientTorus`) comes
with `p : B → V` and an isomorphism `e : Hom(L, ℤ) ≃ X_*(V_K)` such that
`p_*(ν) = e(characterRestriction B L ν)` for all `ν ∈ X_*(B_K)`. That relation is the hypothesis
`hp` of the lifting theorems below.

## Contents

- `rationalCharacterEval_comp_baseChange`: for a homomorphism `m : B_K → Y_K` over `K`, a
  character `ψ` of `Y_K` and a `K`-point `x` of `B_K`, the value of the character `m ≫ ψ` at `x`
  is the value of `ψ` at `m(x)`. It holds by unfolding the evaluation of rational characters.
- `exists_baseChange_lift_of_characterQuotient`: let `p : B → V` and `e` satisfy `hp` for `L`, and
  let `m : B_K → Y_K` be a homomorphism over `K` with `m ≫ ψ ∈ L` for every character `ψ` of
  `Y_K`. Then `m = p_K ≫ φ̄` for some homomorphism `φ̄ : V_K → Y_K` over `K`.
- `exists_baseChange_lift_of_pointQuotient`: the same conclusion when `L = pointAnnihilator B A`
  and `m` sends every point of `A` to `1`. The point of `B_K` attached to `a ∈ A` is
  `(basePointsEquiv F K B).symm a`.
- `exists_characterRestriction_eq_zsmul`: for a torus `B` and a submodule `L ⊆ X^*(B_K)` there is
  an integer `k ≠ 0` such that, for every `f ∈ Hom(L, ℤ)`, `k • f = characterRestriction B L ν` for
  some cocharacter `ν` of `B_K`.

## Proofs

**`exists_baseChange_lift_of_characterQuotient`.** `B_K`, `V_K`, `Y_K` are split
(`isSplitTorus_baseChange_of_isSepClosure`).

1. Pulling characters back along `m` defines a linear map `m_L : X^*(Y_K) → L`, `ψ ↦ m ≫ ψ`.
2. The dual map `Hom(L, ℤ) → Hom(X^*(Y_K), ℤ)` is realized by a linear map
   `s : Hom(L, ℤ) → X_*(Y_K)` with `⟨ψ, s(f)⟩ = f(m ≫ ψ)` (`exists_cocharacterMap_of_pairing`).
3. Since `V_K` is split, the linear map `s ∘ e⁻¹ : X_*(V_K) → X_*(Y_K)` is the cocharacter map of a
   homomorphism `φ̄ : V_K → Y_K` (`exists_hom_of_cocharacterMap`).
4. Homomorphisms out of the split torus `B_K` are determined by their effect on cocharacters
   (`hom_ext_of_cocharacters_over_field`). For a cocharacter `ν` of `B_K`, `hp` gives
   `ν ≫ p_K ≫ φ̄ = s(characterRestriction B L ν)`. By perfectness of the pairing on `Y_K`, the
   equality with `ν ≫ m` reduces to
   `⟨ψ, s(characterRestriction B L ν)⟩ = ⟨m ≫ ψ, ν⟩ = ⟨ψ, ν ≫ m⟩` for every `ψ`. That holds by
   step 2 and associativity of composition.

**`exists_baseChange_lift_of_pointQuotient`.** By the previous theorem it suffices that `m ≫ ψ`
is trivial on `A` for every character `ψ` of `Y_K`. By `rationalCharacterEval_comp_baseChange`,
its value at a point of `A` is `ψ(m(a)) = ψ(1) = 1`.

**`exists_characterRestriction_eq_zsmul`.** `X^*(B_K)` and `L` are free of finite rank. The
inclusion `L → X^*(B_K)` is injective, so some nonzero multiple of the identity of `L` factors
through it: there are `k ≠ 0` and `r : X^*(B_K) → L` with `r(χ) = k • χ` for `χ ∈ L`
(`exists_leftInverse_zsmul_of_injective`). Given `f`, `exists_cocharacterMap_of_pairing` gives a
cocharacter `ν` with `⟨χ, ν⟩ = f(r(χ))` for all `χ ∈ X^*(B_K)`. On `χ ∈ L` this equals
`f(k • χ) = k • f(χ)`.
