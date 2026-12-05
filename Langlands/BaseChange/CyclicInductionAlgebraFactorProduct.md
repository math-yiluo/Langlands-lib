# Product formula for cyclic induction transfer factors

`CyclicInductionAlgebraFactorProductStatement` concerns a cyclic field extension
`L/K` of degree `d` over a number field `K`. Fix a basis `b`, a generator `σ`,
a unitary Hecke character `χ` of `K`, and a nonzero `e ∈ L` satisfying
`σ(e) = (-1)^(m(d-1)) e`. For `γ ∈ GL_m(L)` whose image in `GL_(md)(K)`
is regular semisimple, the local factors of `γ` are one at all but finitely
many places of `K`, and their product is one.

This is the product calculation of Henniart–Herb, *Automorphic Induction for
GL(n) (over Local Nonarchimedean Fields)*, §7.4, printed pp. 165–166. At a
place `i` the module uses `K_i ⊗[K] L` with basis `b.baseChange K_i` and the
image of the same `e`. The upper absolute value is the normalized `K_i`
absolute value of the algebra norm. For a product of the upper completions,
the norm is the product of their field norms, which gives the product of
normalized upper absolute values in §7.4. The archimedean absolute value on
`K_i` includes multiplicity two at a complex place. The calculation uses
unitarity of `χ` to express its local components in the circle and applies
to characters with the norm kernel used in cyclic induction.

`algebraRestrictionEmbedding_tensorMap` checks the lower embedding entry by
entry using the multiplication matrices in the extended basis.
`norm_weylDiscriminantRing_tensorMap` uses the determinants of these
multiplication matrices to transport the norm of the upper discriminant.
The resultant product commutes with the upper coefficient inclusion because
the inclusion intertwines each power of the generators and the
fixed-degree resultant commutes with coefficient maps.

For regular `γ`, `exists_transferFactorTwo_scalar` produces a unit `c ∈ Kˣ`
whose image in `L` is the product of `e` and the cyclic resultant.
`algebraInductionTransferFactor_tensorMap` identifies the phase at each
place with the value of the local character on the image of `c`. The lower
discriminant and the norm of the upper discriminant are both nonzero.
The number-field product formula gives finite support and product one for
the square roots of their absolute values. For the phase,
`diagonal_multiplicative_product` applies to the principal idele of `c`.
The finite places where its phase can differ from one lie in the union of
the character's integral control set and the places where the idele is not
an integral unit. Multiplying the two square-root products as a ratio
and then multiplying by the phase product gives the assertion.
