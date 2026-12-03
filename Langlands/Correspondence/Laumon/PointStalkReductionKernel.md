# The kernel of reduction on stalk cohomology

Suppose the special-fibre comparison `c : T C₀ ⟶ C` for derived reduction
`T` along `𝒪_E ⟶ 𝒪_E/ℓᴺ` is an isomorphism. The theorem
`coefficientChangeStalk_integersModPow_eq_zero_iff` identifies the kernel
on degree-`n` stalk cohomology with the subgroup of multiples of `ℓᴺ`.

Under the morphism description of stalk cohomology, reduction sends `v`
to `ε ≫ T(v) ≫ d_x ≫ Lx*(c)`. All the surrounding factors are isomorphisms,
so if the composite vanishes then `T(v) = 0`. Naturality of the adjunction
unit of extension and restriction then makes `v` vanish after composition
with the unit into the restricted reduction of its target. That unit is
the second morphism of the distinguished triangle in
`integersModPowReduction_distinguished` of weil-conjectures. The first
morphism is multiplication by `ℓᴺ`. Exactness at the second vertex after
applying Hom out of the source of `v` gives that `v` is a multiple of `ℓᴺ`.
Transport this divisibility back by the additive equivalence of cohomology.

Conversely, an integral multiple of `ℓᴺ` maps to zero because the additive
map preserves integer multiples and `ℓᴺ` vanishes in the constant scalar
ring of the reduction. `intCast_pow_eq_zero_Γ_integersModPowRingObj` checks
this in the quotient and maps the equality by the constant sections map.
