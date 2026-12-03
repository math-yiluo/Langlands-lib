# The Artin–Schreier covering near infinity

The module `Langlands.AlgebraicGeometry.ArtinSchreierInfinityCover` constructs a finite covering
of the affine line over a finite field. Over the complement of the origin it is the
Artin–Schreier covering in the coordinate `1 / r`. It uses this covering to describe the
extension by zero of the Artin–Schreier sheaf `ℒ_ψ(1 / r)` across `r = 0` as an isotypic
component of a finite direct image.

All declarations are in the namespace `Langlands.AlgebraicGeometry`.

## Setting

`k` is a finite field with `q = Fintype.card k` elements and `𝔸¹_k = 𝔸(PUnit; Spec k)` is the
affine line, with coordinate `u = lineCoord k`.

| Declaration | Meaning |
| --- | --- |
| `infinityCoverUnit k` | `v = 1 - u ^ (q - 1)` |
| `infinityCoverSource k` | the open `E = D(v)` of `𝔸¹_k` |
| `infinityCoverMap k` | `β : E ⟶ 𝔸¹_k`, the point `r = u ^ q / v` (`AffineSpace.homOfVector`, `divBasicOpen`) |
| `infinityCoverAction k a` | `σ_a : E ⟶ E`, `u ↦ u / (1 + a u)` for `a ∈ k` |
| `infinityCoverBase k` | the open `D(r)` of the target of `β` |
| `infinityCoverOpen k` | the open `E' = β⁻¹ D(r)` of `E` |
| `infinityCoverRestrict k` | `β' = β ∣_ D(r) : E' ⟶ D(r)` |
| `infinityCoverBaseInv k` | `w : D(r) ⟶ 𝔸¹_k`, the point `1 / r` |
| `infinityCoverOpenInv k` | `t : E' ⟶ 𝔸¹_k`, the point `1 / u` |
| `infinityCoverOpenAction k a` | the restriction of `σ_a` to `E'` |

`constantsHom k t` is the ring map `k → Γ(T, ⊤)` given by a morphism `t : T ⟶ Spec k`.
Morphisms into `E` are handled through their coordinate: `infinityCoverSourceLift` lifts a
point of `𝔸¹_k` at which `1 - u ^ (q - 1)` is a unit, and `infinityCoverSource_hom_ext` says
that a point of `E` is determined by its structure morphism to `Spec k` and its coordinate.
The general helper `basicOpenLift` factors a morphism through a basic open `D(b)` when `b`
becomes a unit.

## Main results

| Declaration | Statement |
| --- | --- |
| `isFinite_infinityCoverMap` (instance) | `β` is finite |
| `infinityCoverAction_comp_infinityCoverMap` | `σ_a ≫ β = β` |
| `infinityCoverAction_add` | `σ_(a + b) = σ_a ≫ σ_b` |
| `isPullback_infinityCoverRestrict` | `β'` is the base change of `β` to `D(r)` |
| `isPullback_infinityCoverOpenInv` | `IsPullback t β' AS_q w`, with `AS_q : x ↦ x ^ q - x` |
| `infinityCoverOpenAction_comp_infinityCoverOpenInv` | `σ'_a ≫ t = t ≫ (x ↦ x + a)` |
| `infinityCover_unique_geometricFiber` | one geometric point of `E` above each geometric point outside `D(r)` |
| `nonempty_iso_lowerShriek_artinSchreierSheaf_infinityCoverBaseInv` | `j_!(w^* ℒ_ψ) ≅ image e_ψ` |

The last theorem takes a commutative ring `Λ` in universe `u + 1` in which `q` is invertible
and a character `ψ : AddChar k Λ` with `ψ(c) - 1` a unit for some `c`. Here `j` is the open
immersion of `D(r)` into `𝔸¹_k`, `ℒ_ψ = Etale.artinSchreierSheaf ψ` and
`e_ψ = Etale.isotypicIdempotent β σ _ ψ` is the idempotent of `β_* Λ` cutting out the
`ψ`-isotypic component. Sheaves are sheaves of `Λ`-modules on the small étale sites. The
theorem gives `Nonempty` of the isomorphism.

## Proofs, as implemented

**Ring identities** (section `Ring`, any commutative `k`-algebra `R`). Because `k` has `q`
elements, `(1 + a x) ^ q = 1 + a x ^ q` (`one_add_mul_pow_card`, from
`FiniteField.Polynomial.expand_card`). For `a ≠ 0`, `1 + a x` divides `1 - x ^ (q - 1)`, with
cofactor `∑_{i < q - 1} (-a x) ^ i` (`one_add_mul_mul_geom_sum`). The remaining identities are
stated without inverses, through relations such as `y (1 + a x) = x` for `y = x / (1 + a x)`:

- `mul_one_sub_pow_of_mul_one_add_mul_eq`: `r (1 - x ^ (q - 1)) = x ^ q` implies
  `r (1 - y ^ (q - 1)) = y ^ q`. This is the invariance of `r` under `σ_a`, via
  `(1 - y ^ (q - 1)) (1 + a x) ^ q = 1 - x ^ (q - 1)`.
- `mul_one_add_add_mul_eq`: the substitutions compose additively.
- `pow_card_sub_self_eq_of_mul_eq_one`: `t u = 1`, `r (1 - u ^ (q - 1)) = u ^ q` and `ρ r = 1`
  give `t ^ q - t = ρ`.
- `isUnit_of_pow_card_sub_self_eq`, `isUnit_one_sub_pow_of_pow_card_sub_self_eq` and
  `mul_one_sub_pow_of_pow_card_sub_self_eq` give the converse direction: from
  `t ^ q - t = ρ` with `ρ` a unit and `u t = 1`, both `t` and `1 - u ^ (q - 1)` are units and
  `r (1 - u ^ (q - 1)) = u ^ q` for `ρ r = 1`.

**Points.** `comp_infinityCoverMap_appTop_mul` gives the relation `r (1 - u ^ (q - 1)) = u ^ q`
at every point `g : T ⟶ E`, from `divBasicOpen_mul_self`. `comp_infinityCoverAction_appTop_mul`
gives the relation `y (1 + a u) = u` between the coordinate `y` of `g ≫ σ_a` and `u`. Every
equality of morphisms into `𝔸¹_k` or `E` is proved by `AffineSpace.hom_ext` or
`infinityCoverSource_hom_ext`. The coordinates are then compared with the ring identities,
cancelling the unit `1 - u ^ (q - 1)`, `1 + a u` or `u`.

**Finiteness.** `IsFinite.iff_isIntegralHom_and_locallyOfFiniteType` reduces the instance to two
facts. `β` is locally of finite type because `β ≫ (𝔸¹_k ↘ Spec k)` is the composite of an open
immersion and the structure morphism (`locallyOfFiniteType_of_comp`). `β` is integral because
the ring map on global sections is integral (`isIntegral_infinityCoverMap_appTop`, through
`HasAffineProperty.iff_of_isAffine`):

- `u` is a root of the monic polynomial `X ^ q + r X ^ (q - 1) - r`
  (`isIntegralElem_infinityCoverMap_coord`);
- the global sections of `𝔸¹_k` are polynomials in `u` with constant coefficients
  (`AffineSpace.surjective_eval₂Hom_coord`, from `AffineSpace.isoOfIsAffine`), and the constants
  of `E` come from the target since `β` is a morphism over `Spec k`;
- `Γ(E, ⊤)` is the localization of `Γ(𝔸¹_k, ⊤)` at `v` (`Γ_restrict_isLocalization`), and
  `1 / v = 1 + u ^ (q - 2) (r + u)` is integral.

**The Artin–Schreier square.** `isPullback_infinityCoverOpenInv` is built with
`PullbackCone.IsLimit.mk`. The square commutes by `pow_card_sub_self_eq_of_mul_eq_one`, using
that `u` is a unit on `E'` (`isUnit_comp_infinityCoverOpen_ι_appTop`: `u ^ q = r v` with `r`
and `v` units). Given points `a` of `𝔸¹_k` and `b` of `D(r)` with `a ≫ AS_q = b ≫ w`, the
lift is constructed in three steps:

1. `infinityCoverPullbackPoint` is the point `u = 1 / a` of `𝔸¹_k`;
2. `infinityCoverPullbackSourcePoint` lifts it to `E`, since `1 - u ^ (q - 1)` is a unit;
3. `infinityCoverPullbackLift` lifts to `E'` through the square
   `isPullback_infinityCoverRestrict`, because its image under `β` is `b`.

Uniqueness compares coordinates: both candidates have coordinate an inverse of the coordinate of
`a`.

**The action on `E'`.** `infinityCoverOpenAction` is the lift of `E'.ι ≫ σ_a` through
`isPullback_infinityCoverRestrict`. In the coordinate `t = 1 / u` it is the translation
`Etale.artinSchreierTranslation k a`, since `y (1 + a u) = u` and `t u = 1` give
`(t + a) y = 1`.

**The fibre over `r = 0`.** Let `x` be a geometric point with values in an algebraically closed
field `Ω` outside `D(r)`. Its coordinate is zero, by
`Scheme.Hom.appTop_ne_zero_iff_mem_basicOpen` (the global sections of `Spec Ω` form a field).
`infinityCoverZeroPoint` is the point `u = 0` of `E` over `x ≫ (𝔸¹_k ↘ Spec k)`; it maps to `x`.
Any point `y` of `E` over `x` has `u ^ q = r v = 0`
(`pow_card_eq_zero_of_comp_infinityCoverMap`), hence `u = 0`, and so `y` is the zero point.

**The extension by zero.** The final theorem combines two results of
`Langlands.AlgebraicGeometry.EtaleIsotypicExtensionByZero`.

- `upperStarImageIsotypicIdempotentIso` is applied to the Artin–Schreier square, with
  `AS_q` finite by `AffineSpace.isFinite_artinSchreierMap`. The Artin–Schreier sheaf
  `ℒ_ψ = image (Etale.artinSchreierIdempotent ψ)` is by definition the image of the isotypic
  idempotent of `AS_q` for the translations. So `w^* ℒ_ψ` is the `ψ`-isotypic component of
  `β'_* Λ`.
- `nonempty_iso_openImmersionLowerShriek_image_isotypicIdempotent_of_iso` is applied to the
  square `isPullback_infinityCoverRestrict`, with the hypotheses `infinityCoverAction_add` and
  `infinityCover_unique_geometricFiber`.

## Source

The function `r = u ^ q / (1 - u ^ (q - 1))` is the one-variable form of the local expression
`ξ = τ ^ q y / (1 - τ ^ (q - 1))` of the Artin–Schreier covering `t ^ q - t = x y` near the
point at infinity. N. Katz and G. Laumon use this expression in *Transformation de Fourier et
majoration de sommes exponentielles*, Publ. Math. IHÉS 62 (1985), in the proof of Théorème
(2.4.1) after Lemme (2.4.2). There the covering is compactified over `P¹ × Gₘ`, and Lemme
(2.4.2) decomposes its direct image into the constant sheaf on `P¹ × Gₘ` and the extensions
by zero of the Artin–Schreier sheaves for the nontrivial characters. The theorem here
identifies the component of a single character `ψ` on the one-variable cover `E`, under
the hypothesis that `ψ(c) - 1` is a unit for some `c`.
