# The Bernstein decomposition theorem (Renard VI.7.2), proof

Module `Langlands.Representation.CuspidalSupport.BernsteinDecompositionProof`,
namespace `Langlands.CuspidalSupport`. It proves, without hypotheses, the three
statements of the module `BernsteinDecompositionStatements`
([statements](BernsteinDecompositionStatements.md)) and their conjunction:

| Theorem | Proves exactly |
| --- | --- |
| `bernsteinDecomposition` | `BernsteinDecompositionStatement.{uF, uV}` |
| `bernsteinSplitSubrepresentation` | `BernsteinSplitSubrepresentationStatement.{uF, uV}` |
| `bernsteinDecompositionStatements` | `BernsteinDecompositionStatements.{uF, uV}` |

The third conjunct, `BernsteinBlockAbelianStatement.{uF, uV}`, is the
published theorem `bernsteinBlockAbelian` (module `BernsteinBlockAbelianProof`)
and is used as it stands.

## What is proved

The theorems keep every quantifier of the statements unchanged: every
nonarchimedean local field `F : Type uF` of any characteristic, every group
scheme `G` over `Spec F` with an affine, locally finite type structure map,
every commutative group scheme `T`, morphism `i : T.toGrp ⟶ G` and
cocharacter `ν`, the canonical topology `pointTopology` on `G(F)` with local
compactness and `NonarchimedeanGroup` as hypotheses, and every standard family
`family : BernsteinStandardFamily i ν` (connected reductivity, maximal split
torus, generic `ν` and the structural facts on the standard parabolics). The
field universe `uF` and the carrier universe `uV` are arbitrary and
independent. No admissibility, finite-length, irreducibility or
support-uniqueness premise is added. The theorems use only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

- `bernsteinDecomposition` gives `Renard.IsCategoryDecomposition` of the
  category `SmoothRep.{0, uF, uV} ℂ (rationalPoints G)` by the full Bernstein
  blocks `bernsteinBlockProperty.{uF, uV} i ν family 𝔰`, indexed by the
  inertial classes `𝔰 : BernsteinInertialClass.{uF, max uF uV} i ν family`:
  every smooth representation is the vertex of an actual coproduct cofan with
  one component in each block, and every morphism between objects of distinct
  blocks is zero (Renard (VI.7.2.2)–(VI.7.2.3)).
- `bernsteinSplitSubrepresentation`: every subrepresentation of a smooth
  representation split along the inertial classes is split along them (VI.7.2,
  first Lemma).
- `bernsteinDecompositionStatements`: the conjunction of the two statements
  above and of the abelian structure of each block with its inherited
  preadditive structure.

## Proof

`bernsteinDecomposition` is one application of the published conditional
theorem `bernsteinDecompositionStatement_of_inputs` (module
`BernsteinDecompositionStatementsFromInputs`). Its five hypotheses are four
published statements at the universes the reduction requires, one of them at
two universes. Each is supplied by a published unconditional,
universe-polymorphic theorem:

| Hypothesis | Statement (source) | Theorem used (module) |
| --- | --- | --- |
| `hAssociate` | `RepresentedParabolic.LeviSupercuspidalInductionAssociationStatement.{uF, max uF uV}` (Renard VI.5.4) | `Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation` (`Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof`) |
| `hind` | `RepresentedParabolic.LeviInductionNoSupercuspidalSubquotientStatement.{uF, max uF uV}` (Renard VI.5.2) | `Langlands.Aubert.General.RepresentedParabolic.leviInductionNoSupercuspidalSubquotient` (`Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof`) |
| `hdecomp` | `RationalCuspidalInertiaProductDecompositionStatement.{uF, max uF uV}` (Renard VI.3.5, refined decomposition) | `Langlands.CuspidalSupport.rationalCuspidalInertiaProductDecomposition` (`Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaProductDecompositionProof`) |
| `hwhole` | `RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV}` (Renard VI.3.5, first decomposition) | `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition` (`Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`) |
| `hwhole'` | `RationalWholeCuspidalCategoryDecompositionStatement.{uF, max uF uV}` (the same, at carriers `max uF uV`) | the same theorem at `.{uF, max uF uV}` |

The whole-category splitting enters at two carrier universes: `uV` for the
ambient representations, which are embedded into induced cuspidal pieces, and
`max uF uV` for the inducing representations of the Levi subgroups, where the
support relation of `bernsteinBlockProperty` is evaluated after the lift
`SmoothRep.universeLift.{uF}`. The page of
`BernsteinDecompositionStatementsFromInputs` describes how the reduction
combines the inputs: the geometric exclusion of the induced inertia pieces
from VI.5.2 and the supercuspidality of the inducing pieces, support
uniqueness from VI.5.4, the inertia-product decomposition and the embedding of
every representation into induced cuspidal pieces.

`bernsteinSplitSubrepresentation` applies the published
`bernsteinSplitSubrepresentation_of_decomposition` (module
`BernsteinDecompositionReduction`) to `bernsteinDecomposition`: the
decomposition theorem, applied to the subrepresentation itself, presents it as
a coproduct of block components; the presentation of the ambient
representation is not used.

`bernsteinDecompositionStatements` is the anonymous-constructor triple of
`bernsteinDecomposition`, `bernsteinSplitSubrepresentation` and the published
`bernsteinBlockAbelian`. It agrees with the published equivalence
`bernsteinDecompositionStatements_iff_decomposition`, which assembles the same
triple from the decomposition conjunct.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, VI.7.2 (Theorem, first Lemma and the remark after
the proof of the Theorem, printed pp.181–184 / PDF pp.187–190). Registered
source `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. The inputs
are VI.5.2 and VI.5.4 (printed pp.172–175 / PDF pp.178–181) and VI.3.5
(printed pp.146–147 / PDF pp.152–153).

Renard proves the Theorem by embedding a representation into the finite sum
of the inductions of the cuspidal parts of its Jacquet modules, decomposing
those cuspidal parts along the supercuspidal inertial classes (VI.3.5), and
placing each induced piece in one block with the geometric lemma and VI.5.3;
the uniqueness of supports comes from VI.5.4. The published reduction follows
that route; its page records how it obtains the case of VI.5.3 it needs. The
source deduces the first Lemma from A.IX; the Lean proof instead obtains it
directly from the decomposition of every object. The displayed Hom direct-sum formula on printed p.184 is not
part of the statements and is not proved here.
