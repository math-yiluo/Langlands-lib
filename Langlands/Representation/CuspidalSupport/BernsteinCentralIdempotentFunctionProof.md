# The central idempotent of a block as a characteristic function (Renard VI.10.4, Remark 2): proof

Module `Langlands.Representation.CuspidalSupport.BernsteinCentralIdempotentFunctionProof`,
namespace `Langlands.CuspidalSupport`, universe parameters `uF, uV`.

| Theorem | Proves exactly |
| --- | --- |
| `bernsteinCentralIdempotentFunction` | `BernsteinCentralIdempotentFunctionStatement.{uF, uV}` |

## What is proved

The published statement `BernsteinCentralIdempotentFunctionStatement`
([statements](BernsteinCenterFunctionsStatements.md)), unchanged: for every
nonarchimedean local field `F : Type uF`, group scheme `G`, `T`, `i`, `ν`, the
topology `pointTopology` on `G(F)` with local compactness and
`NonarchimedeanGroup`, every standard family `family`, every inertial class `s`
and every element `z` of `CatCenter` of
`SmoothRep.{0, uF, max uF uV} ℂ G(F)`: `z` is the identity on every object of
the saturated block of `s` and zero on every object of every other saturated
block if and only if, for every cuspidal datum `a` and every `ω ∈ X(M_a)`,
`z` acts on `i_{P_a}^G(ρ_a ⊗ ω)` by `1` when the inertial class of `a` is `s`
and by `0` otherwise.

The universes `uF` and `uV` are arbitrary and independent, and no hypothesis
is added. The theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The theorem is one application of the published conditional theorem
`bernsteinCentralIdempotentFunction_reduction` (module
[`BernsteinCentralIdempotentFunctionReduction`](BernsteinCentralIdempotentFunctionReduction.md)),
which proves `BernsteinCentralIdempotentFunctionReductionStatement.{uF, uV}`:
the target follows from two propositions, supplied as follows.

| Hypothesis | Statement (source) | Term used |
| --- | --- | --- |
| second sentence | `BernsteinCenterFunctionsStatement.{uF, uV}` (Renard VI.10.4, Theorem, second sentence, with Remark 1) | `bernsteinCenterFunctions_reduction` applied as described below |
| idempotents | `BernsteinCentralIdempotentStatement.{uF, max uF uV}` (Renard VI.7.4, first paragraph) | `bernsteinCentralIdempotent_of_decomposition.{uF, max uF uV}` (`BernsteinCentralProjectorReduction`) applied to `bernsteinDecomposition.{uF, max uF uV}` (`BernsteinDecompositionProof`, Renard VI.7.2, Theorem) |

The second sentence is obtained inside the proof term: the published reduction
`bernsteinCenterFunctions_reduction` (module `BernsteinCenterFunctionsReduction`)
applied to

- the first sentence of the Theorem, `BernsteinBlockCenterFunctionsStatement.{uF, uV}`,
  given by the published reduction `bernsteinBlockCenterFunctions_reduction`
  (module `BernsteinBlockCenterFunctionsReduction`) applied to
  `bernsteinBlockHomEquivalence` (`BernsteinBlockHomEquivalenceProof`, Renard
  VI.10.2, Theorem),
  `Langlands.Aubert.General.RepresentedParabolic.inducedProgeneratorCenterInclusion.{uF, max uF uV}`
  (`InducedProgeneratorCenterInclusionProof`, Renard VI.10.4, second Lemma), the
  support invariance term below and `bernsteinInvariantCenterInclusion`
  (`BernsteinBlockCenterFunctionsInvariantCenterProof`, the inclusion
  `ℨ_D^{W(D)} ⊂ ℨ_Ω` of Renard's proof of VI.10.4);
- `bernsteinDecomposition.{uF, max uF uV}` (Renard VI.7.2, Theorem);
- the support invariance for every standard family (Renard VI.5.4):
  `bernsteinAssociatedSupportInvariance_reduction.{uF, uV}`
  (`BernsteinSupportInvarianceReduction`) applied to
  `Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF, max uF uV}`
  (`Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof`).

All these theorems are unconditional and universe-polymorphic. The page of
`BernsteinCentralIdempotentFunctionReduction` describes how the reduction
combines its two inputs: an element of the centre that is the identity on the
block of `s` and zero on the others acts on `i_{P_a}^G(ρ_a ⊗ ω)`, which lies in
the block of `a`, by `1` or `0`; conversely, an element with these scalars has
the same scalars as the VI.7.4 idempotent of `s`, so it equals that idempotent
by the injectivity in the second sentence of the Theorem.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, VI.10.4, Remark 2 after the Theorem (printed p.212 /
PDF p.218). Registered source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. The inputs
are the Theorem of VI.10.4 with Remark 1 and VI.7.4 (printed pp.185–186 / PDF
pp.191–192), through VI.10.2 (printed p.208 / PDF p.214), VI.7.2 (printed
pp.181–184 / PDF pp.187–190) and VI.5.4 (printed pp.173–175 / PDF
pp.179–181).

## Imports

| Module | Used for |
| --- | --- |
| `BernsteinBlockCenterFunctionsReduction` | `bernsteinBlockCenterFunctions_reduction` |
| `BernsteinCenterFunctionsReduction` | `bernsteinCenterFunctions_reduction` |
| `BernsteinCentralIdempotentFunctionReduction` | `bernsteinCentralIdempotentFunction_reduction` |
| `BernsteinCentralProjectorReduction` | `bernsteinCentralIdempotent_of_decomposition` |
| `BernsteinBlockHomEquivalenceProof` | `bernsteinBlockHomEquivalence` |
| `InducedProgeneratorCenterInclusionProof` | `inducedProgeneratorCenterInclusion` |
| `BernsteinBlockCenterFunctionsInvariantCenterProof` | `bernsteinInvariantCenterInclusion` |
| `BernsteinSupportInvarianceReduction` | `bernsteinAssociatedSupportInvariance_reduction` |
| `BernsteinDecompositionProof` | `bernsteinDecomposition` |
| `Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof` | `leviSupercuspidalInductionAssociation` |

Modules without a package prefix are in
`Langlands.Representation.CuspidalSupport`.
