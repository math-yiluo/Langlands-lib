# The induced progenerator of a Bernstein block

`bernsteinInducedProgeneratorTheorem` proves `BernsteinInducedProgeneratorStatement`.
For each standard cuspidal datum and an irreducible norm-kernel summand `ρ₀`
embedded in its restriction, write `Π_D` for the compact induction of `ρ₀`
to the Levi and `Π_Ω` for its normalized induction to `G(F)`. The theorem
gives membership of `Π_Ω` in the prescribed Bernstein block, the projective
lifting property in the block, finite generation over `ℂ[G(F)]`, and
separation of morphisms by `Hom(Π_Ω, −)`.

Block membership follows from the geometric exclusion argument and
Renard VI.5.2. The norm-kernel summand induction lies in the inertia class
on the Levi, and an irreducible subquotient of its ambient induction
cannot have a Jacquet cuspidal quotient in an unrelated class. The
published Jacquet presentation then gives the required induction-defined
block membership.

Uniform coefficient support on the norm kernel makes its compact
fixed-level strata finite. This gives the two inputs for the published
Noetherianity assembly, finiteness of visible cuspidal inertia classes
and the cuspidal/remainder splitting. That assembly uses the Noetherian
endomorphism rings of the cuspidal Levi progenerators, exact finite-type
Jacquet restriction, and the finite test for supercuspidality. The
published induction finite-type reduction then applies the geometric
lemma and induction on Levi dimension. Since `Π_D` is finitely generated,
`Π_Ω` is finitely generated.

Projectivity uses smooth duals. The joint special-compact basis gives
projectivity of `Π_D`, so its smooth contragredient is injective.
Normalized induction preserves injectives by first adjointness and
exactness of Jacquet restriction. Normalized induction commutes with the
contragredient, so the smooth contragredient of `Π_Ω` is injective.
Finite generation and Noetherianity allow the finite-relation argument of
`projective_of_finite_of_dual_injective` to recover projectivity of `Π_Ω`.
The represented and literal standard inductions agree by their published
isomorphism. Epimorphisms in the saturated block are epimorphisms in the
ambient smooth category, which gives the required lifting property.

For an irreducible object of the block, Jacquet detection supplies a
nonzero map from `Π_D` into its standard Jacquet module. The irreducible is
admissible by VI.2.2, so the admissible Hom comparison turns that map into
a map from induction along the opposite parabolic. Independence gives
the nonzero map from `Π_Ω`. For a nonzero morphism between block objects,
its image has an irreducible subquotient in the block. Projectivity lifts
the detected map through that subquotient and the surjection from the
source onto the image. The resulting composite with the original
morphism is nonzero. Applying this to the difference of two morphisms
gives separation.

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, VI.10.1 Theorem, printed p.208 / PDF p.214.
The finite-generation inputs follow VI.7.5. The projectivity argument
uses first adjointness and duality to descend a splitting, and the
generation argument uses the admissible comparison from VI.9.6.3.
Registered source `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
[Exact statement](BernsteinInducedProgeneratorStatement.md) ·
[Projectivity from the smooth contragredient](SmoothProjectivityFromDual.md) ·
[Jacquet detection](BernsteinBlockJacquetFaithfulProof.md)
