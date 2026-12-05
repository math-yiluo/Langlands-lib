# Extension of a character along an integral inclusion

`exists_algHom_extend` applies to an algebraically closed field `Ω`, an `Ω`-subalgebra
`R` of a commutative `Ω`-algebra `A`, and a character `ω : R →ₐ[Ω] Ω`. If `A` is
integral over `R`, there is a character `χ : A →ₐ[Ω] Ω` whose restriction to `R` is `ω`.

The kernel of `ω` is maximal since `ω` is surjective. Lying over gives a maximal ideal
`M` of `A` over this kernel. The inclusion `Ω → A/M` is integral. To see this in Lean,
take a monic polynomial over `R` satisfied by any lift of an element of `A/M` and
apply `ω` to its coefficients. The resulting polynomial vanishes in `A/M`, since
an element of `R` and its value under `ω` have the same image there. Algebraic
closedness identifies `A/M` with `Ω`, and the quotient map followed by this identification
is the required character.

This is the lying-over argument for extending the character of the Satake image in
Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979), §4.2,
Corollary 4.2, source `cartier-1979-representations-padic-groups`. The Lean proof uses
`Ideal.exists_ideal_over_maximal_of_isIntegral` and
`IsAlgClosed.ringHom_bijective_of_isIntegral` from Mathlib.
