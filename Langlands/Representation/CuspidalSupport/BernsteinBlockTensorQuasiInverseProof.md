# The tensor quasi-inverse of the Bernstein block equivalence (Renard VI.10.2): proof

Module `Langlands.Representation.CuspidalSupport.BernsteinBlockTensorQuasiInverseProof`.
Namespace `Langlands.CuspidalSupport`. Universe parameters `uF, uV`.

`bernsteinBlockTensorQuasiInverse` proves `BernsteinBlockTensorQuasiInverseStatement`,
with the same universes and no further hypothesis. Fix a cuspidal datum `a`, an irreducible
smooth `ρ₀` of the common norm kernel of the standard Levi of `a` with an injective map
into the restriction of `a.representation`, and write `Π_Ω` for the normalized induction
of `ind_{⁰M}^{M} ρ₀` along the standard parabolic of `a`. The theorem says two things.
First, `Π_Ω` is an object `P` of the Bernstein block of the inertial class of `a`. Second,
for every object `τ` of the block, the `ℤ`-linear evaluation
`(P ⟶ τ) ⊗[ℤ] P.obj → τ.obj`, `α ⊗ w ↦ α(w)`, is surjective. Its kernel is the span of
the balancing differences `(r ≫ α) ⊗ w − α ⊗ r(w)` with `r ∈ End P`. Together these say
that `Hom_G(Π_Ω, τ) ⊗_{R_Ω} Π_Ω → τ` is bijective.

## The proof

The proof is one application:
`bernsteinBlockTensorQuasiInverse_of_inducedProgenerator bernsteinInducedProgeneratorTheorem`.

- `bernsteinInducedProgeneratorTheorem` (module `BernsteinInducedProgeneratorProof`)
  proves the VI.10.1 statement `BernsteinInducedProgeneratorStatement`. For the same data
  it gives four things: `Π_Ω` lies in the block, `Π_Ω` lifts morphisms along epimorphisms
  of the block, `Π_Ω` is finitely generated, and `Hom(Π_Ω, −)` separates morphisms of the
  block.
- `bernsteinBlockTensorQuasiInverse_of_inducedProgenerator` (module
  `BernsteinBlockTensorQuasiInverseReduction`) uses block membership as the witness `hmem`.
  It uses only the lifting and separation conjuncts. Lifting makes `P` projective in the
  block and separation makes it a separator. For a projective separator,
  `SmoothRep.fullSubcategoryTensorEvaluation_surjective_and_ker` then gives surjectivity
  and the kernel description of the evaluation for every `τ`. This is the categorical
  argument behind Renard's proof of VI.4.1.

Finite generation of `Π_Ω` is not used.
`bernsteinSaturatedBlockTensorEvaluation_surjective_and_ker` proves the
conclusion for any object of the block with the lifting and separation
properties.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VI.10.2, Theorem, printed p.208 / PDF p.214, whose proof refers to the proof of
VI.4.1 (printed pp.150–151). Registered source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

Renard derives the isomorphism `Hom_G(Π_Ω, τ) ⊗_{R_Ω} Π_Ω ≅ τ` in four steps. `Π_Ω` is a
small projective generator. The composite `G_{Π_Ω} ∘ F_{Π_Ω}` is right exact and commutes
with direct sums. Every object of the block is a cokernel of a map between direct sums of
copies of `Π_Ω`, and the five lemma then gives the isomorphism. The Lean proof does not
use smallness, because the reduction above does not need it.

[Exact statement](BernsteinBlockTensorQuasiInverseStatement.md) ·
[Reduction](BernsteinBlockTensorQuasiInverseReduction.md) ·
[Induced progenerator](BernsteinInducedProgeneratorProof.md)

## Imports

| Module | Used for |
| --- | --- |
| `Langlands.Representation.CuspidalSupport.BernsteinBlockTensorQuasiInverseReduction` | `bernsteinBlockTensorQuasiInverse_of_inducedProgenerator`, and the target statement through its imports |
| `Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorProof` | `bernsteinInducedProgeneratorTheorem` |
