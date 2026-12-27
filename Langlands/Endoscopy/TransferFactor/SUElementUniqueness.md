# Uniqueness of the element `s_U` of Langlands–Shelstad §3.4

Module `Langlands.Endoscopy.TransferFactor.SUElementUniqueness`.

## Source

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §3.4, define
the relative factor `Δ_III₁(γ_H, γ_G; γ̄_H, γ̄_G)` through an element `s_U` of the dual of the
torus `U = (T_sc × T̄_sc)/Z_sc`, the image of a pair `(s̃_T, s̃_T̄)` coming from one element of the
simply connected cover. The Library's `IsSUElement` (module
`Langlands.Endoscopy.TransferFactor.InnerForm`) records `s_U` as a character `κ` of `X_*(U_K)`
with conditions along the two maps `left : T_sc → U`, `right : T̄_sc → U` and a triviality
condition on the cocharacters of the subtorus image of `T_sc`, for some choice of conjugating
isomorphisms and of the map `φ : X_*(T_sc) → X_*(T̄_sc)`. Kaletha, *Rigid inner forms of real and
p-adic groups*, Ann. of Math. 184 (2016), proof of Proposition 5.6, uses this factor. The module
proves that the right restriction and the triviality condition, for a `φ` arising in
`IsSUElement`, determine `κ`. These are derived lemmas; they are not numbered statements of the
sources.

## Setting

`F` is a field of characteristic `0` and `K` a separable closure of `F` (`IsSepClosure F K`).
`G` is a group scheme over `F` with an admissible choice `a` of simply connected cover
(`AlgebraicFundamentalGroup.Choice F G`); `i : T → G`, `i' : T' → G` are maximal tori, and
`choiceWithTorus a i hi` is the choice relative to `T`, with preimage torus `T_sc` and its
inclusion `scInclusion` into `G_sc`. `scTorusPoints`, `torusPoints` and `coverPoints` are the maps
`T_sc(K) → G_sc(K)`, `T(K) → G(K)` and `G_sc(K) → G(K)`; `cocharacterEval ν w` is the value
`ν(w)` of a cocharacter at `w ∈ Kˣ`, and `latticeMap f` the map of cocharacter lattices induced by
`f`.

## Contents

### Exponent

- `exists_pullback_eq_nsmul`: if `S`, `S'` are tori and `f : S → S'` is injective on cocharacters,
  there is `c > 0` such that `c α` is pulled back from a character of `S'_K` for every character
  `α` of `S_K`. Proof: a left inverse of `f_*` up to an integer `m ≠ 0`
  (`TorusSurjectionIsogenySection.exists_leftInverse_zsmul_of_injective`), transported to
  characters by the perfect pairing of the split torus `S'_K`; `c = |m|`.
- `monoidHom_eq_one_of_affinePointsTarget`: in the same situation, a homomorphism
  `D : Kˣ → S(K)` with `f ∘ D = 1` is trivial. Proof: write `x = y^c` (`K` is algebraically
  closed); for every character `α` of `S_K`, `α(D x) = (c α)(D y) = χ(f(D y)) = 1` with `χ` from
  the previous item, and a point of a split torus on which all characters are `1` is `1`.

### Conjugation in the simply connected cover

- `scTorusPoints_cocharacterEval_conj`: let `x ∈ G_sc(K)`, `ν ∈ X_*(T_sc)`, `ν' ∈ X_*(T'_sc)`, and
  suppose `(coroot ν')(w) = π(x) (coroot ν)(w) π(x)⁻¹` in `G(K)` for all `w ∈ Kˣ`, where `π` is
  `coverPoints` and `coroot` the map `X_*(T_sc) → X_*(T)`. Then `ν'(w) = x ν(w) x⁻¹` in `G_sc(K)`
  for all `w`. Proof: `x ν(w) x⁻¹` maps into `T'(K)`, so it is `s(w)` for a point `s(w)` of
  `T'_sc` (`exists_scTorusPoints_eq`); `w ↦ s(w)` is a homomorphism (`scTorusPoints_injective`)
  with the same image in `T'(K)` as `ν'`, so `w ↦ s(w)⁻¹ ν'(w)` lies in the kernel of
  `T'_sc → T'`, and it is trivial by `monoidHom_eq_one_of_affinePointsTarget`
  (`corootMap_injective`).

### The map `φ` of an `s_U` datum

- `splittingEval_eq_cocharacterEval`: `Splitting.eval S λ w = cocharacterEval λ w`.
- `affinePointsTarget_cocharacterEval_conj`: if `e`, `e'` are the conjugations by `h`, `h'` of the
  torus of a pinning onto `T_K`, `T'_K` (`IsConjugatingIso`), then for every cocharacter `λ` of
  `T`, `(e' ∘ e⁻¹ ∘ λ)(w) = (h' h⁻¹) λ(w) (h' h⁻¹)⁻¹` in `G(K)`. Proof:
  `Splitting.conjugating_eval` for `e` and `e'`.
- `exists_scTorusPoints_cocharacterEval_conj`: for `F` a nonarchimedean local field, conjugating
  isomorphisms `e`, `e'` as above and `φ : X_*(T_sc) → X_*(T'_sc)` with
  `coroot' (φ ν) = e' ∘ e⁻¹ ∘ coroot ν` (the condition on `φ` in `IsSUElement`), there is one
  `x ∈ G_sc(K)` with `(φ ν)(w) = x ν(w) x⁻¹` for all `ν` and `w`. Proof: write
  `h' h⁻¹ = π(x) t` with `t ∈ T(K)` (`exists_coverPoints_mul_torusPoints`); `t` commutes with the
  values of cocharacters of `T`, so the previous item gives the hypothesis of
  `scTorusPoints_cocharacterEval_conj`.

### Saturation and uniqueness

Fix `left : T_sc → U`, `right : T'_sc → U` with `IsInvariantQuotient` (every point of `U(K)` is a
product `left(x) right(y)`, and `left(x) right(y) = 1` exactly when `x`, `y` map to `z⁻¹`, `z`
for a central `z ∈ G_sc(K)`), a map `φ : X_*(T_sc) → X_*(T'_sc)` and `x ∈ G_sc(K)` with
`(φ ν)(w) = x ν(w) x⁻¹` for all `ν`, `w`.

- `exists_zsmul_sub_eq_of_isInvariantQuotient`: every `y ∈ X_*(U_K)` has `c ∈ X_*(T'_sc)`,
  `ν ∈ X_*(T_sc)` and an integer `n ≠ 0` with `n (y − right_* c) = right_*(φ ν) − left_* ν`.
  Proof: `exists_section_nsmul_of_onto` (module `Langlands.Endoscopy.Rigid.TorusPointFactorization`)
  gives `n > 0` and `a`, `b` with `left_* a + right_* b = n y`. For `ζ ∈ Kˣ` with `ζ^n = 1`,
  `left(a(ζ)) right(b(ζ)) = y(ζ^n) = 1`, so `a(ζ) = z⁻¹` and `b(ζ) = z` in `G_sc(K)` with `z`
  central; then `(b + φ a)(ζ) = z · x z⁻¹ x⁻¹ = 1`, and `b + φ a = n c` by
  `exists_eq_zsmul_of_cocharacterEval_eq_one`. Take `ν = −a`.
- `eq_of_isInvariantQuotient_of_saturation`: two characters `κ`, `κ'` of `X_*(U_K)` (with values in
  `ℂˣ`) that agree on `right_* X_*(T'_sc)` and are both trivial on every `m` with
  `n m = right_*(φ ν) − left_* ν` for some `ν` and `n ≠ 0` are equal. These are the last two
  conditions of `IsSUElement`, in its form. Proof: by the previous item, `y = m + right_* c` with
  `m` of that kind, so `κ(y) = κ(right_* c) = κ'(right_* c) = κ'(y)`.
