# The Bernstein centre as functions on `Ω(G)` (Renard VI.10.4, Theorem, second sentence): proof

Module `Langlands.Representation.CuspidalSupport.BernsteinCenterFunctionsProof`,
namespace `Langlands.CuspidalSupport`, universe parameters `uF, uV`.

| Theorem | Proves exactly |
| --- | --- |
| `bernsteinCenterFunctions` | `BernsteinCenterFunctionsStatement.{uF, uV}` |

## What is proved

The published statement `BernsteinCenterFunctionsStatement`
([statements](BernsteinCenterFunctionsStatements.md)), unchanged: for every
nonarchimedean local field `F : Type uF`, group scheme `G`, `T`, `i`, `ν`, the
topology `pointTopology` on `G(F)` with local compactness and
`NonarchimedeanGroup`, and every standard family `family`, writing
`ind_a ω = i_{P_a}^G(ρ_a ⊗ ω)` for the cuspidal data `a` (carriers in
`Type (max uF uV)`) and `ω ∈ X(M_a)`:

1. every element `z` of `CatCenter` of `SmoothRep.{0, uF, max uF uV} ℂ G(F)`
   acts on every `ind_a ω` by a scalar `f a ω`, where `ω ↦ f a ω` lies in
   `ℂ[X(M_a)]` (`unramifiedRegularFunctions`) and `f a ω = f b ω'` whenever
   `(M_a, ρ_a ⊗ ω)` and `(M_b, ρ_b ⊗ ω')` are associated;
2. two elements of the centre with the same components on every `ind_a ω` are
   equal;
3. every family `f` with the two properties of 1 is the family of scalars of
   some element of the centre.

The universes `uF` and `uV` are arbitrary and independent, and no hypothesis
is added. The theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The theorem is one application of the published conditional theorem
`bernsteinCenterFunctions_reduction` (module
[`BernsteinCenterFunctionsReduction`](BernsteinCenterFunctionsReduction.md)),
which proves `BernsteinCenterFunctionsReductionStatement.{uF, uV}`: the target
follows from three propositions, supplied as follows.

| Hypothesis | Statement (source) | Term used |
| --- | --- | --- |
| first sentence | `BernsteinBlockCenterFunctionsStatement.{uF, uV}` (Renard VI.10.4, Theorem, first sentence, with Remark 1) | `bernsteinBlockCenterFunctions_reduction` applied to the four theorems listed below |
| decomposition | `BernsteinDecompositionStatement.{uF, max uF uV}` (Renard VI.7.2, Theorem) | `bernsteinDecomposition.{uF, max uF uV}` (`BernsteinDecompositionProof`) |
| support invariance | `BernsteinAssociatedSupportInvarianceStatement.{uF, uV} i ν family` for every standard family (Renard VI.5.4) | `bernsteinAssociatedSupportInvariance_reduction.{uF, uV}` (`BernsteinSupportInvarianceReduction`) applied to `Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF, max uF uV}` |

The first sentence is obtained inside the proof term: the published reduction
`bernsteinBlockCenterFunctions_reduction` (module
`BernsteinBlockCenterFunctionsReduction`) applied to

- `bernsteinBlockHomEquivalence` (`BernsteinBlockHomEquivalenceProof`,
  Renard VI.10.2, Theorem),
- `Langlands.Aubert.General.RepresentedParabolic.inducedProgeneratorCenterInclusion.{uF, max uF uV}`
  (`InducedProgeneratorCenterInclusionProof`, Renard VI.10.4, second Lemma),
- the support invariance term of the table above (Renard VI.5.4),
- `bernsteinInvariantCenterInclusion`
  (`BernsteinBlockCenterFunctionsInvariantCenterProof`, the inclusion
  `ℨ_D^{W(D)} ⊂ ℨ_Ω` of Renard's proof of VI.10.4).

All these theorems are unconditional and universe-polymorphic. The page of
`BernsteinCenterFunctionsReduction` describes how the reduction combines its
inputs: the first sentence, applied to the restriction of `z` to the block of
each datum, gives the polynomial scalars; associated twists share an
irreducible subquotient (VI.5.4), which forces the compatibility; the
decomposition (VI.7.2) makes `z` determined by its restrictions to the blocks;
and a prescribed family is realized block by block and assembled over the
decomposition.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, VI.10.4, Theorem, second sentence, and Remark 1
(printed p.212 / PDF p.218). Registered source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. The inputs
are VI.10.2 (printed p.208 / PDF p.214), VI.7.2 (printed pp.181–184 / PDF
pp.187–190) and VI.5.4 (printed pp.173–175 / PDF pp.179–181).

## Imports

| Module | Used for |
| --- | --- |
| `BernsteinBlockCenterFunctionsReduction` | `bernsteinBlockCenterFunctions_reduction` |
| `BernsteinCenterFunctionsReduction` | `bernsteinCenterFunctions_reduction` |
| `BernsteinBlockHomEquivalenceProof` | `bernsteinBlockHomEquivalence` |
| `InducedProgeneratorCenterInclusionProof` | `inducedProgeneratorCenterInclusion` |
| `BernsteinBlockCenterFunctionsInvariantCenterProof` | `bernsteinInvariantCenterInclusion` |
| `BernsteinSupportInvarianceReduction` | `bernsteinAssociatedSupportInvariance_reduction` |
| `BernsteinDecompositionProof` | `bernsteinDecomposition` |
| `Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof` | `leviSupercuspidalInductionAssociation` |

Modules without a package prefix are in
`Langlands.Representation.CuspidalSupport`.
