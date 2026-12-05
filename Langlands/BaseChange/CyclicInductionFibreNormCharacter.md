# The norm-kernel character in completion coordinates

`Langlands.BaseChange.cyclicInductionFibreNormCharacter` proves
`CyclicInductionFibreNormCharacterStatement`. It gives a Hecke character
of `K` whose kernel is the image of the idele-class norm from the cyclic extension `L/K`.
The input is a circle-valued homomorphism `κ` on `Fˣ` whose kernel is exactly the
determinant-norm image `N_{E/F}(Eˣ)` for the finite extension `E/F`. At a finite place
`p` with a single place above it, the component is `κ`, read through
`φ : K_p ≃+* F` and `Circle.toUnits`. The ring isomorphism
`ψ : K_p ⊗[K] L ≃+* E` must carry the scalar `a ⊗ 1` to the image of `φ a` in `E`.
The fields of the number-field extension and those in the local coordinates can lie in
independent universes.

The proof uses the compatibility of the determinant norm with the two coordinate
isomorphisms (`Algebra.norm_eq_of_equiv_equiv`). The isomorphism on the units induced by `ψ`
identifies the norm image in `K_pˣ`, transported by `φ`, with the norm image in `Fˣ`.
The equality `κ.ker = N_{E/F}(Eˣ)` and preservation and reflection of `1` under
`Circle.toUnits` give the determinant-norm image from the completed tensor product
as the kernel of the pullback of `κ`. The theorem
`HeckeCharacter.cyclicNormKernelCharacterAtPlace` extends this pullback to the required global
character.

This is the choice in Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, §8.2 (printed p. 173). Source ID `henniart-herb-1995-induction`,
SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
