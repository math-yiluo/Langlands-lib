# Coefficient automorphisms on congruence subgroups of extended models

Let `M` be an integral model over a domain `R` with fraction field `K` of a
`K`-group `G`. Let `A` be a domain with fraction field `L` over `R` and `K`, and
let `M.baseChange A L` be the base-changed `A`-model of the `L`-group. This file
proves that a coefficient automorphism `σ` of `L` over `K` that preserves the
image of `A` preserves each congruence subgroup of the base-changed model, and
it applies this to the unramified base change.

## Ideal powers

`algEquiv_mem_image_maximalIdeal_pow_iff` is the ring-theoretic input. Let `A`
be local with `A → L` injective, and let `σ` preserve the image of `A`. Then
`σ` preserves the image of every power `𝔪^n` of the maximal ideal. The proof
transports `σ` to a ring automorphism `e` of `A`. A ring automorphism of a
local ring maps the maximal ideal onto itself, so `e` maps each `𝔪^n` onto
itself.

## Coordinates of extended sections

`baseChangeCoordinate` pulls a regular function of the original model back to
the base-changed model. `adjoin_range_baseChangeCoordinate` shows that these
pulled-back functions generate the coordinate algebra over `A`.
`baseChange_integralCoordinateAlgHom` computes an extended section on a
pulled-back function, using `affineSchemePointEquiv_ringPointBaseChangeEquiv_symm`.

`baseChange_reductionAt_eq_one_iff` is the coordinate criterion. An extended
section reduces to the identity modulo `𝔪^n` exactly when each of its
original-model coordinates is congruent modulo `𝔪^n` to that coordinate of the
identity section. The forward direction comes from
`reductionAt_eq_iff_integralCoordinates`. For the converse, the two quotient
algebra maps agree on a generating set, so they are equal.

`mem_baseChange_congruenceSubgroupAt_iff` restates the criterion for a point of
`G(L)`. The point must be an integral point of the base-changed model, and its
generic coordinates minus those of `1` must lie in the image of `𝔪^n` in `L`.
This uses `algebraMap_baseChangeSectionsEquiv_coordinate`.

## Galois stability

`rationalConjugate_mem_baseChange_congruenceSubgroupAt_iff` shows that `σ`
preserves and reflects membership in each congruence subgroup of the
base-changed model. Coefficient conjugation applies `σ` to each generic
coordinate and fixes the coordinates of `1`. The integral-point part is
`mem_baseChange_integralPoints_rationalConjugate_iff`, and the ideal-power part
is `algEquiv_mem_image_maximalIdeal_pow_iff`.

For an integral model over `𝒪[F]` of a group over a nonarchimedean local field
`F`, `rationalConjugate_mem_baseChangeUnramified_congruenceSubgroupAt_iff`
specializes this to `L = inertiaFixedField F`, `A = fixedFieldIntegers F` and
`σ ∈ Gal(L/F)`. The integer ring is preserved by `unramifiedIntegerRange_conjugate_iff`.
`rationalConjugate_mem_baseChangeUnramified_congruenceSubgroup_iff` is the
first congruence subgroup, using `congruenceSubgroupAt_one`.

These are the Galois-stability properties of congruence subgroups used in the
proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Corollary B.10.14, and of Remark B.10.15 in the corrections of
1 November 2024.
