# A torus point separating the Weyl double cosets

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math.
Soc. 37 (2024), §8.5, p. 224, fix a standard parabolic subgroup `P` and `w ∈ W(P, Q)` and prove
the following lemma: if `a ∈ 𝔄_Q` is regular, that is `⟨β, H_Q(a)⟩ ≠ 0` for all `β ∈ Φ_Q`, then
`w'⁻¹ H_Q(a) ∉ w⁻¹ H_Q(a) + 𝔞_0^P` for every `w' ∈ {}_Q W_P \ {w}`. Here `{}_Q W_P` is the set
defined in §6.7, p. 206; by the lemma of §6.7 (Bruhat decomposition, p. 207) it is a set of
representatives for the double cosets `W^Q \ W / W^P` and for `Q(F) \ G(F) / P(F)`. On p. 225 the
lemma is recalled for every `w' ∈ {}_Q W_P \ {w}` before the polynomials
`f(x) = ∏_i (x - a^{w((μ_P)_i)})` and
`g(λ, x) = ∏_{w' ∈ {}_Q W_P \ {w}} ∏_i (x - a^{w'((μ_{P_{w'}})_i + λ) - wλ})` are said to be
coprime for generic `λ`.

This module constructs an adelic torus point `t` and a real parameter `μ₀` with a separation
property of this kind, in the form used by the module `StandardCase`. In the theorem
`ParabolicRootPresentation.exists_separating_torusPoint` the selected element is a normalizer
point `n`, and the elements `w' ∈ {}_Q W_P \ {w}` are replaced by the normalizer points lying
outside the rational double coset `Q(F) n P(F)`.

## Scope and notation

The declarations `Langlands.Global.ArthurTruncation.realParameterPairing_realCharacterDualMap`, `rationalCharacterRestrictReal_comp`,
`parameterOfReal`, `complexParameterPairing_parameterOfReal`, `complexParameterEval`,
`complexParameterEval_apply`, `cocharacterDual`, `realParameterPairing_cocharacterDual` and
`rationalCharacterRestrictReal_eq_relativeWeylFullRealAction` are stated for group schemes over an
arbitrary field `F`. The declarations `realParameterPairing_characterLog_map`,
`exists_intrinsic_characterLog_eq` and `ParabolicRootPresentation.exists_separating_torusPoint`
assume that `F` is a number field.

Real and complex character parameters of `G` are the tensor products `ℝ ⊗_ℤ X` and `ℂ ⊗_ℤ X` with
`X` the group of rational characters of `G`, and the real character dual is the group of additive
maps `X → ℝ`. The pairing `⟨μ, ℓ⟩ = realParameterPairing μ ℓ` pairs real character parameters
with the real character dual, and for a number field `H = characterLog` is the logarithm from
adelic points to the real character dual.

## Pairing lemmas

- `Langlands.Global.ArthurTruncation.realParameterPairing_realCharacterDualMap`: for a homomorphism `f : G → H` of group schemes, a
  real parameter `μ` of `H` and `ℓ` in the real character dual of `G`,
  `⟨μ, f_* ℓ⟩ = ⟨f^* μ, ℓ⟩`, where `f_* = realCharacterDualMap` and
  `f^* = rationalCharacterRestrictReal f`.
- `realParameterPairing_characterLog_map`: `⟨μ, H(f(x))⟩ = ⟨f^* μ, H(x)⟩` for an adelic point `x`
  of `G`.
- `rationalCharacterRestrictReal_comp`: `(f ≫ g)^* = f^* ∘ g^*`.
- `parameterOfReal`: the complexification map from real to complex character parameters;
  `complexParameterPairing_parameterOfReal`: the complex pairing of `parameterOfReal μ` with `ℓ`
  is the real number `⟨μ, ℓ⟩`.
- `complexParameterEval ℓ`: the complex linear form `λ ↦ complexParameterPairing λ ℓ` on complex
  parameters; `complexParameterEval_apply` unfolds it.
- `cocharacterDual ζ`: for a cocharacter `ζ` of a commutative group scheme `A`, the element
  `ψ ↦ ⟨ψ, ζ⟩` of the real character dual of `A`; `realParameterPairing_cocharacterDual`: its
  pairing with a real character `Z` of `A` is the pairing of `Z` with `1 ⊗ ζ`.
- `exists_intrinsic_characterLog_eq`: if `A` is a split torus, every element of its real character
  dual is `H(x)` for some `x` in `PositiveRealTorus.intrinsicSubgroup F A`.
- `rationalCharacterRestrictReal_eq_relativeWeylFullRealAction`: let `i : T → G` be a
  monomorphism, `u ∈ normalizerPoints i`, and `σ` an automorphism of `T` through which `u⁻¹`
  normalizes `i`. Then `σ^* Y = u · Y` for real characters `Y` of `T`, where `u · Y` is
  `relativeWeylFullRealAction` of the class of `u`.

## The separating point

`ParabolicRootPresentation.exists_separating_torusPoint`. Let `G` be affine over `F`, locally of
finite type and connected reductive, `p : P → G` a closed immersion with `P` affine, and
`r : ParabolicRootPresentation p l a` a root presentation with Levi `l : M → P` and split component
`a : A → M`, where `A` is a split torus; write `i = r.data.i : T → G` for its maximal split torus.
Let `q : Q → G`, `l' : M' → Q` and `c : M' → M` be homomorphisms and `n ∈ normalizerPoints i` with
`IsWeylConjugation p l q l' n c`. Then there are a real character parameter `μ₀` of `P` and an
adelic point `τt` of `T` such that

- `τt ∈ PositiveRealTorus.intrinsicSubgroup F T`;
- `t = i(τt)` commutes with the image of every point of `M'(𝔸)` under `l' ≫ q`;
- for every `w ∈ normalizerPoints i` that is not of the form `x n y` with `x ∈ rationalImage F q`
  and `y ∈ rationalImage F p`, and all `y, y₀ ∈ P(𝔸)` with `p(y) = w⁻¹ t w` and
  `p(y₀) = n⁻¹ t n`, one has `⟨μ₀, H(y) - H(y₀)⟩ ≠ 0`, with `H` the logarithm of `P`.

## Proof

The pairing lemmas are proved as follows.

- `Langlands.Global.ArthurTruncation.realParameterPairing_realCharacterDualMap`: by induction on the tensor `μ`. For a pure tensor
  the two sides agree by definition, and both sides are additive in `μ`.
- `realParameterPairing_characterLog_map`: the Library identity `characterLog_map` rewrites
  `H(f(x))` as `f_* H(x)`, and the previous lemma applies.
- `rationalCharacterRestrictReal_comp`: by induction on the tensor `μ`. For a pure tensor the
  claim follows from `rationalCharacterRestrictReal_tmul` and `characterRestrict_comp`, and both
  sides are additive.
- `parameterOfReal` is defined as the tensor product of the inclusion `ℝ → ℂ` with the identity of
  the character group (`AlgebraTensorModule.map`).
  `complexParameterPairing_parameterOfReal` is proved by induction on the tensor `μ`: on a pure
  tensor both pairings are computed by simplification, and both sides are additive.
- `complexParameterEval ℓ` has `λ ↦ complexParameterPairing λ ℓ` as underlying function; additivity
  and homogeneity come from the linearity of the complex pairing in `λ`.
  `complexParameterEval_apply` holds by definition.
- `cocharacterDual ζ` sends a rational character `ψ` to the integer pairing of its class in the
  character lattice with `ζ`, viewed as a real number; it is additive because the lattice pairing
  is. `realParameterPairing_cocharacterDual` is proved by induction on the tensor `Z`: on a pure
  tensor the two sides agree after unfolding `cocharacterDual`, and both sides are additive.
- `exists_intrinsic_characterLog_eq`: for a splitting of `A`, the Library isomorphism
  `PositiveRealTorus.positiveLogEquiv` identifies the intrinsic positive subgroup with the real
  character dual by the logarithm; the preimage of the given element is the required point.
- `rationalCharacterRestrictReal_eq_relativeWeylFullRealAction`: inverting the hypothesis shows
  that `u` normalizes `i` through `σ⁻¹`. The claim is then proved by induction on the tensor `Y`:
  on a pure tensor it follows from `rationalCharacterRestrictReal_tmul`,
  `relativeWeylFullRealAction_tmul`, `relativeWeylLatticeAction_mk` and `weylAction_eq`, and both
  sides are additive.

For the separating point, write `ν = r.data.ν`, `J = r.data.J`.

1. *The parameter.* Take reflection data `D` for the relative roots
   (`relativeRootReflectionExistence`) and, by `restrictedCorootChamber_nonempty`, a real
   character `Y` of `T` with `⟨Y, α^∨⟩ = 0` for `α ∈ J` and `⟨Y, α^∨⟩ > 0` for the simple roots
   `α ∉ J`. The torus factors through `M` by `τ_M = standardLeviTorusFactor`. By the Library
   theorem `standardLeviCharacterAnnihilator`, the real characters of `T` annihilated by the
   coroots of `J` are exactly the restrictions along `τ_M` of real characters of `M`; so
   `Y = τ_M^* μ_M`. With a retraction `π : P → M` of `l`
   (`IsRationalLeviSubgroup.exists_unipotentRadical_retraction`), put `μ₀ = π^* μ_M`; then
   `(τ_M ≫ l)^* μ₀ = Y`.
2. *The point.* By `exists_intrinsic_characterLog_eq` there is `x_A` in the intrinsic positive
   subgroup of `A` whose logarithm is `cocharacterDual` of the cocharacter
   `r.splitComponentCocharacter`. Let `s₀ = r.data.f(x_A) ∈ T(𝔸)` and `τt = σ_n(s₀)`, where `σ_n`
   is an automorphism of `T` through which `n` normalizes `i`. Both are in the intrinsic positive
   subgroup (`PositiveRealTorus.map_intrinsicSubgroup_le`), and
   `t = i(τt) = n i(s₀) n⁻¹` (`conj_map_of_isNormalizingPoint`, module `Torus`), with
   `i(s₀)` the image of `a(x_A)` under `l ≫ p`.
3. *Commutation.* By `IsWeylConjugation.adelic_comp_eq`, the image of `m' ∈ M'(𝔸)` is
   `n (l ≫ p)(c(m')) n⁻¹`. The split component is central in `M`, so `a(x_A)` commutes with
   `c(m')`, and conjugating by `n` shows that `t` commutes with the image of `m'`.
4. *Separation.* Let `w` be as in the statement and `u = n⁻¹ w ∈ normalizerPoints i`. Then
   `w⁻¹ t w = u⁻¹ i(s₀) u = i(σ_u(s₀))`, where `σ_u` is an automorphism through which `u⁻¹`
   normalizes `i`. Since `p` is injective on adelic points, `y = (τ_M ≫ l)(σ_u(s₀))` and
   `y₀ = (τ_M ≫ l)(s₀)`. By the pairing lemmas and step 1,
   `⟨μ₀, H(y)⟩ = ⟨Y, H(σ_u(s₀))⟩ = ⟨u · Y, H(s₀)⟩` and `⟨μ₀, H(y₀)⟩ = ⟨Y, H(s₀)⟩`, and for any
   real character `Z` of `T`, `⟨Z, H(s₀)⟩ = r.splitComponentEvaluation (r.data.f^* Z)`. Hence
   `⟨μ₀, H(y) - H(y₀)⟩` is minus the split-component evaluation of the restriction to `A` of the
   displacement `Y - u · Y`.
5. The class of `u` is not in `standardRelativeWeylGroup i ν J`: otherwise `u` would be a rational
   point of the standard Levi
   (`StandardLeviNormalizerQuotient.mk_mem_standardRelativeWeylGroup_iff`), hence of `P`, and
   `w = n u` would be of the excluded form. Therefore the Library theorem
   `ParabolicRootPresentation.evaluation_restrict_displacement_pos`, applied to `Y`, gives that
   the evaluation in step 4 is positive, so the pairing is negative and in particular nonzero.
