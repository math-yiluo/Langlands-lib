# Unitary root products under a positive real shift

This module proves the elementary estimate behind the ratio bound of Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
VI.4.1(ii), printed pp. 312–313 (`waldspurger-2003-plancherel`): the ratio is
introduced on p. 312 and the displayed inequality is at the top of p. 313,
before (10). On a unitary
parameter, a root factor `⟨λ, α̌⟩` vanishing on a unitary hyperplane is bounded
by a constant times its value at the parameter shifted by a positive real
character. Waldspurger uses this for the shift by `ε` times the modulus
character as `ε → 0⁺`.

The setting is a group scheme `G` over a nonarchimedean local field, with
integral valuation image `Λ`, regular functions `R`, unramified characters
`X` and unitary unramified characters `Xu` of `G(F)`.

## Coordinates in an integral basis

`unramifiedBasisCoordinates G B y` is the tuple of values of the unramified
character `y` on the vectors of an integral basis `B` of `Λ`. It is read
through the descent `rationalImageUnramifiedDescend` of `y` to the valuation
image.

- `unramifiedBasisCoordinates_mul`: coordinates are multiplicative in the
  character.
- `norm_unramifiedBasisCoordinates_unitary`: a unitary character has
  coordinates of absolute value `1`.
- `unramifiedBasisCoordinates_of_pos`: a character with positive real values
  has positive real coordinates.
- `continuous_unramifiedBasisCoordinates`: each coordinate is a continuous
  function of the character, being evaluation at a point of `G(F)`.

All four statements reduce to a point `g` of `G(F)` projecting onto the basis
vector (`rationalValuationImageProjection_surjective`), where the descent is
the value of the character at `g` (`rationalImageUnramifiedDescend_projection`).

- `rationalUnramifiedBasisLaurentEquiv_val`: the regular function given by a
  Laurent polynomial `p` in the coordinates of `B` takes at `y` the value of
  `p` at the coordinates of `y`. The proof is by induction on `p`. For a
  monomial with exponent `m`, the basis vector combination `Σ mᵢ Bᵢ` is sent
  by the descent of `y` to `Π yᵢ^{mᵢ}`.
- `rationalUnramifiedBasisCoordinateRoot_val`: the coordinate root of `B` with
  value `a` takes at `y` the value `y₀ − a`, where `y₀` is the first
  coordinate of `y`.

## The shift inequality

- `mul_sq_norm_sub_le_sq_norm_smul_sub`: for `|t| = |a| = 1` and real `s`,
  `s |t − a|² ≤ |s t − a|²`. The difference is `(s − 1)²`.
- `norm_sub_le_shift`: for `s > 0`, `|t − a| ≤ s^{-1/2} |s t − a|`.

`rationalUnitaryPoleShiftConstant G qs x` is the product over the list `qs` of
unitary basis poles of `|x₀|^{-1/2}` raised to the multiplicity, where `x₀` is
the first coordinate of `x` in the basis of the pole. It is nonnegative and
depends continuously on `x` (`continuous_rationalUnitaryPoleShiftConstant`).
The trivial character has all coordinates `1` (`unramifiedBasisCoordinates_one`),
so the shift constant of the trivial character is `1`
(`rationalUnitaryPoleShiftConstant_one`).

`norm_rationalUnitaryPoleProduct_le_shift`: let `x` be an unramified character
with positive real values. Then at every unitary parameter `u`,

```text
|Q(u)| ≤ c(x) |Q(u x)|,
```

where `Q` is the product of the root factors of `qs` and `c(x)` is the shift
constant. The proof is by induction on the list. For one root factor, the first
coordinate of `u x` is `s t` with `t` the unimodular coordinate of `u` and
`s > 0` that of `x`, and the root value is unimodular. So the factor is bounded
by `norm_sub_le_shift`, raised to the multiplicity.
