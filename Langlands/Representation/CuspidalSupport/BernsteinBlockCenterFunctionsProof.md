# The centre of a Bernstein block (Renard VI.10.4, Theorem, first sentence): proof

Module `Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsProof`,
namespace `Langlands.CuspidalSupport`, universe parameters `uF, uV`.

| Theorem | Proves exactly |
| --- | --- |
| `bernsteinBlockCenterFunctions` | `BernsteinBlockCenterFunctionsStatement.{uF, uV}` |

## What is proved

The published statement `BernsteinBlockCenterFunctionsStatement`
([statements](BernsteinCenterFunctionsStatements.md)), unchanged: for every
nonarchimedean local field `F : Type uF`, every group scheme `G` over `Spec F`
with affine, locally finite type structure map, every `T`, `i`, `ν`, the
topology `pointTopology` on `G(F)` with local compactness and
`NonarchimedeanGroup`, every standard family `family` and every cuspidal datum
`a = (M, ρ)` with carrier in `Type (max uF uV)`:

- every `i_P^G(ρ ⊗ ω)`, `ω ∈ X(M)`, lies in the saturated Bernstein block of
  `a`;
- there are a subalgebra `O` of `X(M) → ℂ` whose underlying set is the set of
  elements of `unramifiedRegularFunctions` (the algebra `ℂ[X(M)]`) constant on
  the association classes of the twists `(M, ρ ⊗ ω)`, and a ring isomorphism
  `e` from `CatCenter` of the block onto `O`, such that every central `z` acts
  on every `i_P^G(ρ ⊗ ω)` by the scalar `e z ω`.

The universes `uF` and `uV` are arbitrary and independent, and no hypothesis
is added. The theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The theorem is one application of the published conditional theorem
`bernsteinBlockCenterFunctions_reduction` (module
[`BernsteinBlockCenterFunctionsReduction`](BernsteinBlockCenterFunctionsReduction.md)),
which proves `BernsteinBlockCenterFunctionsReductionStatement.{uF, uV}`: the
target follows from four propositions. Each is supplied by an unconditional,
universe-polymorphic theorem of the Library:

| Hypothesis | Statement (source) | Theorem used (module) |
| --- | --- | --- |
| P1 | `BernsteinBlockHomEquivalenceStatement.{uF, uV}` (Renard VI.10.2, Theorem: `Hom(Π_Ω, −)` is an equivalence of the block with modules over `(End Π_Ω)ᵐᵒᵖ`) | `bernsteinBlockHomEquivalence` (`BernsteinBlockHomEquivalenceProof`) |
| P2 | `RepresentedParabolic.InducedProgeneratorCenterInclusionStatement.{uF, max uF uV}` (Renard VI.10.4, second Lemma: the centre of `End(i_P^G Π_D)` consists of inductions of central elements of `End(Π_D)`) | `Langlands.Aubert.General.RepresentedParabolic.inducedProgeneratorCenterInclusion` (`InducedProgeneratorCenterInclusionProof`) |
| P4 | `BernsteinAssociatedSupportInvarianceStatement.{uF, uV} i ν family` for every standard family (Renard VI.5.4: associated data have inductions with the same irreducible subquotients) | `bernsteinAssociatedSupportInvariance_reduction.{uF, uV}` (`BernsteinSupportInvarianceReduction`) applied to `Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF, max uF uV}` (`Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof`) |
| P5 | `BernsteinInvariantCenterInclusionStatement.{uF, uV}` (Renard's proof of VI.10.4: `ℨ_D^{W(D)} ⊂ ℨ_Ω`) | `bernsteinInvariantCenterInclusion` (`BernsteinBlockCenterFunctionsInvariantCenterProof`) |

For P4, `bernsteinAssociatedSupportInvariance_reduction` proves that the
represented form of VI.5.4,
`RepresentedParabolic.LeviSupercuspidalInductionAssociationStatement.{uF, max uF uV}`,
implies `BernsteinAssociatedSupportInvarianceStatement` for every standard
family, quantified exactly as the third hypothesis of the reduction; the
represented form is the theorem `leviSupercuspidalInductionAssociation`.

The page of `BernsteinBlockCenterFunctionsReduction` describes how the
reduction combines these inputs: by the equivalence P1, a central element `z`
of the block is determined by its component at `Π_Ω`, and every central
endomorphism of `Π_Ω` is such a component; P2 writes that component as the
induction of some `ζ` in the centre `ℨ_D` of `End Π_D`; the VI.4.4
description of `ℨ_D` (proved in the module `BernsteinBlockCenterFunctionsLevi`)
gives the polynomial function `ω ↦ Ψ ζ ω`, which is the scalar of `z` on
`i_P^G(ρ ⊗ ω)` because `i_P^G Π_D` maps onto that representation; P4 makes the
function constant on association classes, and P5 shows that every such
invariant function is reached.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, VI.10.4, Theorem, first sentence, and Remark 1
(printed p.212 / PDF p.218; the proof occupies printed pp.209–212 / PDF
pp.215–218). Registered source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. The inputs
are VI.10.2 (printed p.208 / PDF p.214) and VI.5.4 (printed pp.173–175 / PDF
pp.179–181).

## Imports

| Module | Used for |
| --- | --- |
| `BernsteinBlockCenterFunctionsReduction` | `bernsteinBlockCenterFunctions_reduction` |
| `BernsteinBlockHomEquivalenceProof` | `bernsteinBlockHomEquivalence` |
| `InducedProgeneratorCenterInclusionProof` | `inducedProgeneratorCenterInclusion` |
| `BernsteinBlockCenterFunctionsInvariantCenterProof` | `bernsteinInvariantCenterInclusion` |
| `BernsteinSupportInvarianceReduction` | `bernsteinAssociatedSupportInvariance_reduction` |
| `Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof` | `leviSupercuspidalInductionAssociation` |

Modules without a package prefix are in
`Langlands.Representation.CuspidalSupport`.
