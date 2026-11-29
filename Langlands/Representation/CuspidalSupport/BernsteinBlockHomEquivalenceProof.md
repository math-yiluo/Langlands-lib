# The module category of a Bernstein block

`bernsteinBlockHomEquivalence` proves `BernsteinBlockHomEquivalenceStatement`.
For the induced progenerator `Π_Ω`, its block membership makes it an object
`P` of the specified Bernstein block. The functor `preadditiveCoyonedaObj P`
sends a block object `X` to `Hom(P, X)`, with the action of `(End P)ᵐᵒᵖ` by
precomposition. The theorem asserts that this functor is an equivalence.

The proof uses `bernsteinBlockHomEquivalence_of_inducedProgenerator` with
`bernsteinInducedProgeneratorTheorem`. The block has the required coproducts,
and finite generation over `ℂ[G(F)]` gives preservation of those coproducts
by `Hom(P, −)`. The lifting and separation properties give projectivity
and generation, so the small-progenerator equivalence applies to this Hom
functor.

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, VI.10.2, Theorem, printed p.208 / PDF p.214.
Registered source `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
[Exact statement](BernsteinBlockHomEquivalenceStatement.md) ·
[Induced progenerator](BernsteinInducedProgeneratorProof.md) ·
[Categorical reduction](BernsteinBlockHomEquivalenceReduction.md)
