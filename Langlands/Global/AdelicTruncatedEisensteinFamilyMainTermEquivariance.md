# Split-component equivariance of induced forms and relative Eisenstein series

The module `Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermEquivariance` proves that the
split component `A_Q` of a standard Levi `M_Q(𝔸)` acts by an explicit character on the functions
that make up the main part of the constant term of an Eisenstein series.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), §6, decomposes the constant term along `Q` as
`E_P(φ, λ)_Q = M_Q(φ, λ) + ℰ_Q(φ, λ)` ((12), printed p.322), where `M_Q` is a sum of relative
Eisenstein series `E^Q_{Q_w}(M(w, λ)φ, wλ)`. In §7 (printed p.324) the regularized integrals
`I_Q` of these terms are computed by integrating out `A_Q`. That computation uses the fact that
each term transforms under `A_Q` by a character `a ↦ a^x`. This module proves that fact, with
the exponent `x`, for the relative Eisenstein series and their meromorphic continuations.

## Notation

`fam` is a standard parabolic family of `G` over a number field `F`. For a standard index `J`,
`P_J = M_J U_J` is its standard parabolic, `A_J` the split component of `P_J`, and
`RestrictionSplitCentre.canonicalSubgroup F (fam.M J)` the canonical subgroup of `M_J(𝔸)`
attached to `A_J` (the group written `A_{M_J}` or `A_J` in the literature). `fam.positiveSplitComponent J`
is the positive split component of `P_J(𝔸)`. `parameterPower F P x y = y^x` is the character
of `P(𝔸)` attached to `x ∈ X^*(P) ⊗ ℂ`, and `halfModulusParameter F P = ρ_P`.

For `P_L ⊆ P_J` (`L ≤ J`), `fam.nestedExponentRestrict hLJ : X^*(P_L) ⊗ ℂ → X^*(P_J) ⊗ ℂ` restricts
an exponent on `A_L` to `A_J ⊆ A_L` and reads the result as a parameter of `P_J`; it sends
`ρ_L` to `ρ_J` (`nestedExponentRestrict_halfModulusParameter`). For a nested pair `t`,
`t.relativeEisensteinSeries f g = ∑_{γ ∈ P_L(F) \ P_J(F)} f(γ g)`.

A form `ψ` is *split-component equivariant* (`IsSplitComponentEquivariant`) if
`ψ(a g) = a^{ρ_L} ψ(g)` for `a` in the canonical subgroup of `M_L(𝔸)`. For an Iwasawa compact
`K`, `hK.parameterTwist ψ μ` is the twist `ψ_μ(g) = ψ(g) m_{P_L}(g)^μ`, where `m_{P_L}` is the
height map defined by `K`.

## Results

- `isOpen_nonempty_preimage_regularParameter`: for a parabolic root presentation `r` of a
  connected reductive group, a linear isomorphism `eqv : X ≃ X^*(P) ⊗ ℂ` and a linear chart
  `e : ℂ^n ≃ X`, the set of `x` in the chart for which `eqv x` is `R`-regular
  (`IsRegularParameter`) is open and nonempty. It is open by `isOpen_setOf_isRegularParameter`
  and nonempty by `regularParameter_nonempty`.
- `map_levi_mem_positiveSplitComponent` and `exists_canonical_preimage_of_positive`: the image
  of the canonical subgroup of `M_J(𝔸)` in `P_J(𝔸)` is the positive split component of `P_J`.
  Both follow from `RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup`.
- `positive_mul_of_splitCentre_mul` and `splitCentre_mul_of_positive_mul`: for a function `f`
  on `G(𝔸)`, the equations `f(a g) = a^x f(g)` for all `a` in the canonical subgroup of
  `M_J(𝔸)` are equivalent to the same equations for all `a` in the positive split component of
  `P_J(𝔸)`.
- `hasPolynomialOrbit_zero_of_positive_mul` and `positive_mul_of_hasPolynomialOrbit_zero`: the
  equations for the positive split component are equivalent to `fam.HasPolynomialOrbit J x 0 f`,
  that is, a polynomial orbit of degree `0` with exponent `x`. The second direction uses that a
  polynomial function of degree `0` is constant.
- `parameterTwist_splitCentre_mul`: if `ψ` is split-component equivariant for `P_J`, then the
  twist satisfies `ψ_μ(a g) = a^{μ + ρ_J} ψ_μ(g)` for `a` in the canonical subgroup of `M_J(𝔸)`.
  The proof combines the equivariance of `ψ` with the multiplicativity of the height on that
  subgroup (`IsIwasawaCompact.heightPower_map_mul`).
- `NestedLeviParabolic.relativeEisensteinSeries_positive_mul`: let `P_L ⊆ P_J` and let `f` be
  left invariant under `U_L(𝔸) M_L(F)` with `f(y g) = y^x f(g)` for `y` in the positive split
  component of `P_L(𝔸)`. Then
  `t.relativeEisensteinSeries f (y g) = y^{x'} t.relativeEisensteinSeries f g` for `y` in the
  positive split component of `P_J(𝔸)`, where `x' = fam.nestedExponentRestrict hLJ x`. No
  summability is assumed: Mathlib's `tsum` of a nonsummable family is `0`, and both sides
  are then `0`. The proof writes the hypothesis as a polynomial orbit of degree `0`, restricts
  it to `A_J` with `nestedPolynomialOrbitRestriction`, and moves the translation inside the sum
  with `NestedLeviParabolic.relativeEisensteinSeries_unnormalizedAction`.
- `NestedLeviParabolic.relativeContinuation_splitCentre_mul`: let `ψ` be left invariant under
  `U_L(𝔸) M_L(F)` and split-component equivariant for `P_L`. Let `E(μ)` be a function of
  `μ ∈ X^*(P_L) ⊗ ℂ` such that `μ ↦ E(μ)(g)` is meromorphic in coordinates with domain of
  holomorphy `D` for every `g`, and such that `E(μ)` is the relative series of `ψ_μ` for `μ` in
  a set `O` that is open and nonempty in every linear chart. Then for every `μ ∈ D`,
  `E(μ)(a g) = a^{x} E(μ)(g)` for `a` in the canonical subgroup of `M_J(𝔸)`, with
  `x = fam.nestedExponentRestrict hLJ μ + ρ_J`. On `O` this is the previous result, applied to
  `ψ_μ` with exponent `μ + ρ_L`, since `ρ_L` restricts to `ρ_J`. Both sides are meromorphic in
  `μ` with domain `D`; the factor `μ ↦ a^x` is entire. The identity therefore extends from `O`
  to `D` by `IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open`.
- `NestedLeviParabolic.relativeImaginaryContinuation_splitCentre_mul`: the same conclusion when
  `E(μ)` is known to equal the relative series wherever the parameter of the intrinsic
  parabolic `P_L ∩ M_J` of `M_J` (`intrinsicNestedParameterEquiv`) is `R`-regular for the
  intrinsic root presentation. These are the continuations provided by
  `RelativeEisensteinImaginaryContinuationStatement`. The set `O` of such parameters is open and
  nonempty in every chart by `isOpen_nonempty_preimage_regularParameter`, applied to the
  intrinsic standard family of `M_J`.
- `NestedLeviParabolic.relativeImaginaryContinuation_splitCentre_mul_of_eq`: the previous
  result stated for an index `J'` with `J = J'` and `L ≤ J'`. The equivariance then holds for
  the canonical subgroup of `M_{J'}(𝔸)` with exponent
  `fam.nestedExponentRestrict hLJ' μ + ρ_{J'}`. This form is needed when the two indices are
  equal but not definitionally equal, for instance when one of them is built from a finite set
  of simple roots by intersecting with the set of simple roots. The proof substitutes `J'` by
  `J`.

## Use

In the splitting of the main term, `LocalTruncatedEisensteinFamilyMainTermSplittingStatement`,
the main part `M_Q` is a finite sum of continued relative Eisenstein series at imaginary
parameters. The last two results give each of these terms the `A_Q`-equivariance with an
explicit exponent. The factorization of the regularized integral `I_Q` requires this
equivariance as a hypothesis.
