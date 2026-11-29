# Galois action on the lattices of an anisotropic quadratic torus

Module `Langlands.GroupScheme.Rational.QuadraticAnisotropicTorusLattices`
works with a torus `T` over a field `F` and a Galois extension `L/F` of
degree two. The declarations are in
`Langlands.GroupScheme.QuadraticAnisotropicToralKernel`.

`galois_eq_of_ne_one` and `galois_mul_self` use the degree formula for the
Galois group. Every element other than the identity is the quadratic
involution `σ`.

For a character `χ` of `T_L`, the sum `χ + σ(χ)` is invariant. The
invariant-lattice theorem `galoisInvariantLattices` realizes it as the
base change of a character of `T`. Anisotropy forces that character to
vanish by `TorusAnisotropicPart.hom_eq_zero_of_isAnisotropic`. This gives
`character_galois_eq_neg`. When `T_L` is split, the pairing between its
two lattices is perfect. Moving `σ` from a cocharacter to the character
side of the pairing gives `cocharacter_galois_eq_neg`.

`exists_descent_character_comp_cocharacter` applies both signs. The
composite `χ ≫ ν` is fixed because `(-χ) ≫ (-ν) = χ ≫ ν`.
The definitions of the two lattice actions express this equality as
compatibility with the canonical descent isomorphisms. Then
`Descent.GaloisHom.exists_hom` gives the endomorphism over `F`.

The quadratic calculation is a derived application of lattice descent
and anisotropy to the coroot decomposition used in the proof of
Proposition 6.25 in Platonov–Rapinchuk, *Algebraic Groups and Number
Theory* (1994), printed pp. 394–395 (PDF pp. 404–405).
The registered source is `platonov-rapinchuk-1994-algebraic-groups-number-theory`
with SHA-256 `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`.
