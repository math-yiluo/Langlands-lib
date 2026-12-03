# Factorization of the Artin–Schreier covering near infinity

The module `Langlands.AlgebraicGeometry.ArtinSchreierInfinityFactorization` base-changes the
covering `β : E ⟶ 𝔸¹_k` of `Langlands.AlgebraicGeometry.ArtinSchreierInfinityCover` (the point
`r = u ^ q / (1 - u ^ (q - 1))`) along the function `r = z / x`. The result is a covering that
factors as a universal homeomorphism followed by a smooth morphism. All declarations are in the
namespace `Langlands.AlgebraicGeometry`.

## Setting

`k` is a finite field with `q` elements, `Y₀` a scheme with `c : Y₀ ⟶ Spec k`, and
`z : Γ(Y₀, ⊤)`. On `𝔸¹_{Y₀} = 𝔸(PUnit; Y₀)`, `relCoord Y₀` is the coordinate and `relPull z` the
pullback of `z`.

| Declaration | Meaning |
| --- | --- |
| `frobeniusOver f` | the `q`-power Frobenius of a scheme `X` with `f : X ⟶ Spec k`: `Scheme.iterateFrobenius` for `q = p ^ n` |
| `infinityFactorSource Y₀` | the open `W₁ = D(x)` of `𝔸¹_{Y₀}` |
| `infinityFactorZeta c z` | `ζ : W₁ ⟶ 𝔸¹_k`, the point `z / x` |
| `infinityFactorBaseUnit z`, `infinityFactorBase k z` | the function `s ^ q - z ^ (q - 1) s` on `𝔸¹_{Y₀}` and its basic open `M` |
| `infinityFactorBaseMap c z` | `μ : M ⟶ E`, the point `U = z / s` |
| `infinityCoverFrobenius k` | `Φ = frobeniusOver` of `E`, the point `u ↦ u ^ q` |
| `infinityFactorCover c z` | `N = pullback Φ μ` |
| `infinityFactorCoverMap c z` | `κ : N ⟶ W₁`, the point `x = s (1 - u ^ (q - 1))` |

## Main results

| Declaration | Statement |
| --- | --- |
| `frobeniusOver_comp`, `frobeniusOver_appTop`, instance | `Φ` is over `Spec k`, is `s ↦ s ^ q` on global sections, and is a universal homeomorphism |
| `isPullback_infinityFactorCover` | `IsPullback (pullback.fst Φ μ) κ β ζ` |
| instance `IsFinite (infinityFactorCoverMap c z)` | `κ` is finite |
| instance `IsUniversalHomeomorphism (pullback.snd Φ μ)` | `ρ : N ⟶ M` is a universal homeomorphism |
| instance `Smooth ((infinityFactorBase k z).ι ≫ 𝔸(PUnit; Y₀) ↘ Y₀)` | `M ⟶ Y₀` is smooth |
| `infinityFactorCoverMap_over` | `κ` followed by `W₁ ⟶ Y₀` equals `ρ` followed by `M ⟶ Y₀` |

So the composite `N ⟶ W₁ ⟶ Y₀` is the universal homeomorphism `ρ` followed by a smooth
morphism.

## Proofs, as implemented

**Frobenius.** `cardExponent k` is an exponent `n` with `#k = p ^ n`, from `FiniteField.card`.
`isFrobenius_frobeniusOver` comes from `Scheme.isFrobenius_iterateFrobenius` of
weil-conjectures. The weil-conjectures lemmas `Scheme.Hom.IsFrobenius.comp_eq` and
`Scheme.Hom.IsFrobenius.isUniversalHomeomorphism` give the morphism over `Spec k` and the
universal homeomorphism.

**Ring identities** (section `Ring`). Over a `k`-algebra, `(1 - x ^ (q - 1)) ^ q =
1 - (x ^ q) ^ (q - 1)` (`one_sub_pow_card_sub_one_pow_card`). If `s ^ q - z ^ (q - 1) s` is a
unit, then so are `s` (`isUnit_of_isUnit_pow_card_sub`) and `1 - U ^ (q - 1)` for `U s = z`
(`isUnit_one_sub_pow_of_isUnit_pow_card_sub`). If `s (1 - u ^ (q - 1)) = x`, then
`s ^ q - (s u ^ q) ^ (q - 1) s = x ^ q` (`pow_card_sub_mul_pow_eq`).

**Points.** As in `Langlands.AlgebraicGeometry.ArtinSchreierInfinityCover`, every morphism is
described by its coordinates, through relations without inverses:

- `comp_infinityFactorZeta_appTop_mul`: `r x = z`;
- `comp_infinityFactorBasePoint_appTop_mul`: `U s = z`;
- `infinityFactorCover_relation`: `u ^ q s = z` on `N`, from the pullback condition and
  `comp_infinityCoverFrobenius_ι_appTop`;
- `comp_infinityFactorCoverMap_appTop`: the coordinate of `κ` is `s (1 - u ^ (q - 1))`.

The square commutes (`infinityFactorCover_comm`). From `r (1 - u ^ (q - 1)) = u ^ q`,
`r' s (1 - u ^ (q - 1)) = z = u ^ q s` and the units `s` and `1 - u ^ (q - 1)`, the two values
`r` and `r'` agree.

**The pullback property.** It is built with `PullbackCone.IsLimit.mk`. Given a point `u` of `E`
and a point `x` of `W₁` with the same image `r`, `infinityFactorLiftCoord` is
`s = x / (1 - u ^ (q - 1))`. Then `z = s u ^ q` (`infinityFactorLift_z`). Hence
`s ^ q - z ^ (q - 1) s = x ^ q` is a unit, and the point `s` lies in `M`
(`infinityFactorLiftBase`). Its image under `μ` is `u ^ q`, the image of `u` under `Φ`
(`infinityFactorLift_condition`). `infinityFactorLift` is the induced point of the pullback `N`.
Its image under `κ` is `x` (`infinityFactorLift_comp_infinityFactorCoverMap`). Uniqueness
(`eq_infinityFactorLift`) compares the coordinates `s`, cancelling the unit `1 - u ^ (q - 1)`.

**Instances.** `κ` is finite as the base change of the finite `β` (`isFinite_infinityCoverMap`)
through `MorphismProperty.of_isPullback`. `ρ` is a universal homeomorphism as the base change of
`Φ`. `M ⟶ Y₀` is smooth as an open immersion followed by the smooth projection of the affine
line.

## Source

N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*, Publ.
Math. IHÉS 62 (1985), proof of Théorème (2.4.1). Near the point at infinity they factor the
function `(τ, y) ↦ τ ^ q y / (1 - τ ^ (q - 1))` as the radicial surjective morphism
`(τ, y) ↦ (τ ^ q, y / (1 - τ ^ (q - 1)))` followed by the smooth morphism
`(τ', y') ↦ τ' y'`. The module implements this factorization for the base change along
`z / x`, with `s = x / (1 - u ^ (q - 1))` in the role of `y'`.
