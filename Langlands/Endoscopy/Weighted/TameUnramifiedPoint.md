# Character values of the permutation point

Let `F` be a nonarchimedean local field with separable closure `Ω`, let `T` be an
`F`-torus, and let `E ⊆ Ω` be a finite Galois extension of `F` over which `T`
splits. Let `A` be a field with `F ⊆ E ⊆ A ⊆ Ω` (as a compatible tower of
algebras). For a cocharacter `x` of `T_E` and a family `c : Gal(E/F) → Aˣ`, the
Library's `ArithmeticComparison.permutationPoint F E A T x c` is the point

`P = ∏_{r ∈ Gal(E/F)} (r x)(c(r)) ∈ T(A)`,

the product over `r` of the Galois-conjugate cocharacter `r x`, extended to `A`,
evaluated at `c(r)`. This is the point used in
`ArithmeticComparison.frobenius_value` to build unramified torus points with a
prescribed Kottwitz invariant.

The module computes the character values of `P` after extending coefficients to
`Ω`: for every character `χ` of `T_Ω`,

`χ(P) = ∏_r c(r) ^ ⟨r̃⁻¹ χ, x⟩`,

where `r̃ ∈ Gal(Ω/F)` is a lift of `r` (`r.liftNormal Ω`), `x` is viewed as a
cocharacter of `T_Ω`, and `⟨ , ⟩` is the pairing of characters and cocharacters.
Indeed `χ(P) = ∏_r c(r) ^ ⟨χ, r x⟩` by the character-value formula for points
built from cocharacters, and `⟨χ, r̃ x⟩ = ⟨r̃⁻¹ χ, x⟩` because the pairing is
invariant under the Galois action on both lattices.

## The point attached to a Kummer field

Now let `A` be a field frame of `F` with uniformizer `ϖ`, `B` a tame frame with roots
`ϖ_n` of `ϖ`, `E_n = F(μ_n, ϖ_n)` the Kummer field and `H = Gal(E_n/F(μ_n))`. For a
torus `T` split over `E_n`, a cocharacter `x` of `T_{E_n}`, a character `χ` of `T_Ω`
and `g ∈ Gal(E_n/F)`, put

`φ_χ(g) = g(ϖ_n) ^ ⟨χ, g x⟩ ∈ Ω`.

Applying `ArithmeticComparison.frobenius_value` with `E = L = E_n` to the family
`Q(r) = r(ϖ_n)` on `H` (and `1` off `H`) and the uniformizer `ϖ` gives a point
`t ∈ T(F^ur)` such that

- its image in `T(Ω)` has character values `χ(t) = ∏_{r ∈ H} φ_χ(r)`;
- its Kottwitz value is the inertia projection of a cocharacter `y'` whose class in
  the full Galois coinvariants of `X_*(T_Ω)` is the class of `x`.

The point is `t₀ = ∏_{r ∈ H} (r x)(r ϖ_n)`. Its Frobenius norms are the values of
unramified cocycles representing the class of `x`, which are trivial on inertia.

## Lean

- `geometricValue_permutationPoint' F E A T hT hE x c χ`: the formula
  `χ(P) = ∏_r c(r) ^ ⟨χ, r x⟩`, with `r x` transported to `Ω` by
  `cocharacterLattice.towerExtension F E Ω T`.
- `geometricValue_permutationPoint F E A T hT hE x c χ`: the formula above. The
  value of `c(r)` in `Ω` is `Units.map (algebraMap A Ω) (c r)`, the cocharacter
  `x` is transported to `Ω` by `cocharacterLattice.towerExtension F E Ω T`, and
  the lift of `r` is `r.liftNormal Ω`. The torus hypothesis `hT` supplies the
  affineness of `T` that the extension of cocharacters along field towers uses.
- `TameFrame.kummerFactor B n T x χ g`: the factor `φ_χ(g)`.
- `TameFrame.exists_kummerPoint B n T hT hE x`: the point `t ∈ T(F^ur)`
  (`torusKPoints F F T`) with the two properties above. Its image in `T(Ω)` is
  `affinePointMap` along the inclusion of the maximal unramified extension into `Ω`;
  the character values are a product over the elements of `Gal(E_n/F)` lying in
  `B.kummerInertia n`; the Kottwitz value is `torusKottwitz F F T hT t`.

## Proof notes

Unfolding `permutationPoint`, the extension of a coefficient-evaluation point from
`A` to `Ω` is the coefficient evaluation over `Ω` of the extended coefficients and
cocharacters (`InducedCocharacterBasis.relativeExtend_coefficientEvaluation_sum`),
so `geometricValue_coefficientEvaluation_sum` turns `χ(P)` into the product of
`c(r) ^ ⟨χ, ν_r⟩`, where `ν_r` is `r x` extended from `E` to `A` and then to `Ω`.
Factor by factor, the two-step extension equals the direct extension from `E` to
`Ω` (`extendGeometricCocharacters_extend`, which needs `T_Ω` split and a unit of
`E` of infinite order, here the image of a uniformizer of `F`), and the direct extension is
`cocharacterLattice.towerExtension` (`ArithmeticComparison.extend_eq_tower`). This
is the primed formula. For the unprimed one,
transporting `r x` to `Ω` gives `r̃` applied to the transport of `x`
(`cocharacterLattice.towerExtension_galois`, since `r̃` restricts to `r` on
`E`), and `latticePairing_galoisRepresentation_right` moves `r̃` to the character
side as `r̃⁻¹`.

For `TameFrame.exists_kummerPoint`, the family `Q` is `TameFrame.inertiaFamily`, whose
equivariance and valuation are `TameFrame.inertiaFamily_equivariant` and
`TameFrame.inertiaFamily_valuation`; the uniformizer is `FieldFrame.uniformizerUnit`,
of normalized order `1`. `ArithmeticComparison.frobenius_value` then supplies `t`, its
image as the permutation point of `x` and `Q`, and the Kottwitz value. The primed
character formula, applied with `A = E_n`, gives `χ(t) = ∏_r Q(r) ^ ⟨χ, r x⟩`, and
the factors with `r ∉ H` are `1`.
