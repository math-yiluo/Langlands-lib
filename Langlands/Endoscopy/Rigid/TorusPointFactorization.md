# Homomorphisms out of a torus presented by its points

Module `Langlands.Endoscopy.Rigid.TorusPointFactorization`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion), pp. 604–606, defines homomorphisms out of a quotient torus such
as `(T₁ × T₂)/Z` by prescribing them on points: a pair of homomorphisms that is trivial on the
kernel of `T₁ × T₂ → (T₁ × T₂)/Z` descends to the quotient. The module proves the descent
statement needed for this, for tori over a field of characteristic `0`, using only `K`-points. It is
a derived lemma; it is not a numbered statement of the source.

## Setting

`F` is a field of characteristic `0` and `K` a separable closure of `F` (`IsSepClosure F K`).
`T`, `T'`, `U`, `V` are commutative group schemes over `F`, assumed to be tori where stated
(`IsTorus`). `left : T ⟶ U`, `right : T' ⟶ U`, `m₁ : T ⟶ V`, `m₂ : T' ⟶ V` are homomorphisms. For a
torus `S`, `X^*(S_K)` and `X_*(S_K) = Ylat F K S` are the character and cocharacter lattices of the
base change `S_K`, `latticeMap f` is the map of cocharacter lattices induced by `f`, and
`affinePointsTarget` is the map on `K`-points.

## Contents

- `rationalCharacterEval_affinePointsTarget`: for `f : S ⟶ S'`, a character `ψ` of `S'_K` and a
  `K`-point `x` of `S`, `ψ(f(x)) = (f^*ψ)(x)`, where `f^*ψ` is the pulled-back character
  (`characterLattice.pullback`). Proof: naturality of the comparison between rational points of
  `S_K` and `K`-points of `S` (`GaloisPointComparison.baseChangeCoeffEquiv_map`).
- `latticePairing_latticeMap`: `⟨ψ, f_*ν⟩ = ⟨f^*ψ, ν⟩` for a character `ψ` of `S'_K` and a
  cocharacter `ν` of `S_K`. Proof: associativity of composition.
- `character_eq_zero_of_rationalCharacterEval`: a character of `S_K`, for a torus `S`, that takes
  the value `1` at every `K`-point of `S` is zero. Proof: `S_K` is split; for every cocharacter
  `ν`, `2^⟨ψ, ν⟩ = ψ(ν(2)) = 1` in `Kˣ`, and `2` has infinite order since `K` has characteristic
  `0`, so `⟨ψ, ν⟩ = 0`; the character–cocharacter pairing of a split torus is perfect.
- `pullbackPair_injective`: if `U` is a torus and every `K`-point of `U` is a product
  `left(x) · right(y)`, then `ψ ↦ (left^*ψ, right^*ψ)`,
  `X^*(U_K) → X^*(T_K) × X^*(T'_K)`, is injective. Proof: if both pullbacks vanish, `ψ` is trivial
  on all products `left(x) · right(y)`, hence on `U(K)`; apply the previous item.
- `exists_cocharacterMap_of_pairing`: for a split torus `A` over `K`, every `ℤ`-linear map
  `g : M → Hom(X^*(A), ℤ)` is `m ↦ ⟨·, s m⟩` for a linear map `s : M → X_*(A)`. Proof: the pairing
  is perfect.
- `exists_section_nsmul_of_onto`: if `T`, `T'`, `U` are tori and every `K`-point of `U` is a
  product `left(x) · right(y)` (hypothesis `honto`), there are `n > 0` and linear maps
  `s₁ : X_*(U_K) → X_*(T_K)`, `s₂ : X_*(U_K) → X_*(T'_K)` with
  `left_* (s₁ ν) + right_* (s₂ ν) = n • ν` for every `ν`. Proof: steps 1–2 of the proof below.
- `cocharacterEval_factor_eq_one`: for cocharacters `y` of `T_K`, `y'` of `T'_K` and `x ∈ Kˣ`, if
  `(left_* y + right_* y')(x) = 1` then `(m₁_* y + m₂_* y')(x) = 1`, given the kernel hypothesis
  `hker`: `left(x) · right(y) = 1 → m₁(x) · m₂(y) = 1` for all `K`-points `x` of `T`, `y` of `T'`.
- `latticeMap_add_eq_zero_of_points`: under `hker`, with `V` a torus, `left_* y + right_* y' = 0`
  implies `m₁_* y + m₂_* y' = 0`. Proof: a cocharacter of `V_K` is determined by its values on
  `Kˣ` (`cocharacterEvalHom_injective`).
- `exists_hom_factor_of_points` (main result): if `T`, `T'`, `U`, `V` are tori, every `K`-point of
  `U` is a product `left(x) · right(y)` (hypothesis `honto`), and `hker` holds, then there is a
  homomorphism `m : U ⟶ V` with `left ≫ m = m₁` and `right ≫ m = m₂`.

## Proof of `exists_hom_factor_of_points`

Write `i = (left^*, right^*) : X^*(U_K) → X^*(T_K) × X^*(T'_K)`, injective by
`pullbackPair_injective`. Steps 1–2 are the proof of `exists_section_nsmul_of_onto`.

1. By `TorusSurjectionIsogenySection.exists_leftInverse_zsmul_of_injective` there are `n > 0` and
   a linear `r` with `r ∘ i = n · id` (the sign of the integer it provides is absorbed into `r`).
2. Dualizing `r` with `exists_cocharacterMap_of_pairing` gives linear maps
   `s₁ : X_*(U_K) → X_*(T_K)` and `s₂ : X_*(U_K) → X_*(T'_K)` with
   `left_* (s₁ ν) + right_* (s₂ ν) = n • ν` for every `ν` (checked by pairing with characters and
   `latticePairing_latticeMap`).
3. Put `Q(ν) = m₁_* (s₁ ν) + m₂_* (s₂ ν)`. For every `x ∈ Kˣ` with `x^n = 1`,
   `(left_* s₁ν + right_* s₂ν)(x) = ν(x^n) = 1`, so `Q(ν)(x) = 1` by `cocharacterEval_factor_eq_one`.
   Hence `Q(ν)` is divisible by `n` in `X_*(V_K)` (`exists_eq_zsmul_of_cocharacterEval_eq_one`), and
   since multiplication by `n` is injective on `X_*(V_K)` (`ylat_smul_injective`), `Q = n · l` for a
   unique linear map `l : X_*(U_K) → X_*(V_K)`.
4. `Q(left_* y + right_* y') = n • (m₁_* y + m₂_* y')`: apply `latticeMap_add_eq_zero_of_points` to
   `(s₁(left_* y + right_* y') − n y, s₂(left_* y + right_* y') − n y')`, which `left_* + right_*`
   sends to `0` by step 2. In particular `l ∘ left_* = m₁_*` and `l ∘ right_* = m₂_*`.
5. `l` is Galois-equivariant: for `σ`, the pair `(s₁(σν) − σ s₁ν, s₂(σν) − σ s₂ν)` is sent to `0`
   by `left_* + right_*` (step 2 and equivariance of `latticeMap`, `torusAction_latticeMap`), so
   `latticeMap_add_eq_zero_of_points` gives `Q(σν) = σ Q(ν)`, and `n` can be cancelled.
6. `exists_hom_of_latticeMap` gives `m : U ⟶ V` with `m_* = l`. The equalities `left ≫ m = m₁` and
   `right ≫ m = m₂` hold after base change to `K` because homomorphisms out of a split torus over a
   field are determined by their cocharacters (`IsSplitTorus.hom_ext_of_cocharacters_over_field`),
   and base change to `K` is faithful on homomorphisms of tori
   (`MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective`).
