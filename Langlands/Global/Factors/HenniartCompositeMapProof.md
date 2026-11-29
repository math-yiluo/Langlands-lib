# Henniart's 3.8 for the composite map at `K`: assembly

The module `Langlands.Global.Factors.HenniartCompositeMapProof` proves
`Langlands.Global.PoleComparison.HenniartCompositeMapStatement.{uF, uK, uW, uP, uE}`
as `Langlands.Global.PoleComparison.henniartCompositeMapProperties`, at all five
universe levels. The statement is the Library's form of Henniart (2000), §3.8 (a)–(c),
for the composite map at a p-adic field `K`
([target statement](HenniartCompositeMapStatement.md)).

The target says the following. Let `E/F` be a Galois extension of number fields with
compact adele quotient, and `c` an arithmetic class family. Let `v` be a finite place
of `F`, and `ψ` a nontrivial additive character of `F_v` with the certified pole
comparisons. Let `T` be a generated positive isometry from the relative Weil image to
the relative automorphic image at `v`. Then for every prime `p` with
`residuePrime v = p`, every p-adic field `K` and every `ℚ_p`-algebra isomorphism
`f : K ≅ F_v`, the composite `henniartCompositeMap F E c v h K f T` satisfies
`Correspondence.LatticeMap.HenniartProperties K`. This property is the conjunction of
`OperationProperties` and `FactorProperties` at `K`.

## Declarations

- `henniartCompositeMapStatement_of_inputs` (reduction). It takes four statements as
  hypotheses and proves the target at the same universes:
  - `RelativeIsometryOperationStatement.{uF, uW, uP}`: the contragredient, twist and
    character clauses of `T` at `F_v`;
  - `RelativeIsometryFactorStatement.{uF, uW, uP, uE}`: the determinant and pair-factor
    clauses of `T` at `F_v`;
  - `HenniartCompositeOperationStatement.{uF, uK, uW, uP}`: transport of the operation
    clauses to the composite at `K`;
  - `HenniartCompositeFactorStatement.{uF, uK, uW, uP, uE}`: transport of the factor
    clauses to the composite at `K`.
- `henniartCompositeMapProperties` (the target). It applies the reduction to the
  Library's proofs of the four statements:
  - `relativeIsometryOperation`
    ([RelativeIsometryOperationProof](RelativeIsometryOperationProof.md));
  - `relativeIsometryFactor`
    ([RelativeIsometryFactorProof](RelativeIsometryFactorProof.md));
  - `henniartCompositeOperation`
    ([HenniartCompositeOperationProof](HenniartCompositeOperationProof.md));
  - `henniartCompositeFactor`
    ([HenniartCompositeFactorProof](HenniartCompositeFactorProof.md)).

The final theorem has no hypotheses: the four statements enter only through these
proved theorems.

## Proof

The reduction introduces all the data of the target: the fields `F` and `E` with their
instances, the class family `c` with `hc : IsArithmeticClassFamily c`, the place `v`,
the additive character `ψ` with `hψ : RelativeCertifiedPoleComparisons F E c v ψ`, the
isometry `T` with `hT : RelativeGeneratedPositiveIsometry F E c v T`, and then `p`, its
`Fact p.Prime` instance, `h`, `K` and `f`. The goal is `HenniartProperties K Φ` for the
composite `Φ`. It is by definition a conjunction, and the two components are proved
separately.

- **Operation properties.** `RelativeIsometryOperationStatement` applied to
  `F E c hc v ψ hψ T hT` gives `RelativeIsometryOperations F E c v T`.
  `HenniartCompositeOperationStatement` applied to `F E c v T hT`, this bundle and
  `p h K f` gives `OperationProperties K Φ`.
- **Factor properties.** `RelativeIsometryFactorStatement` applied to
  `F E c hc v ψ hψ T hT` gives `RelativeIsometryFactors F E c v T`.
  `HenniartCompositeFactorStatement` applied to `F E c v T`, this bundle and `p h K f`
  gives `FactorProperties K Φ`.

This is the route given under "Assembly (3.8)" in the Markdown of the target pair. The
proof uses no property of the composite beyond these four statements. It uses no local
Langlands result and not `HenniartGlobalizationStatement`. The compiled theorem depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Universes

`HenniartCompositeMapStatement` has level parameters `uF uK uW uP uE`. The four inputs are
used at the matching levels: the two statements at `F_v` at `uF uW uP` and
`uF uW uP uE`, and the two transport statements at `uF uK uW uP` and `uF uK uW uP uE`.

## Provenance

Henniart (2000), *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Invent. Math. 139, §3.8 (a)–(c), printed p. 451. Henniart obtains 3.8 from
Proposition 2.6 "par transport de structure". In the Library, the relative form of
Proposition 2.6 at `F_v` is the pair `RelativeIsometryOperationStatement` and
`RelativeIsometryFactorStatement`, and the transport of structure is the pair
`HenniartCompositeOperationStatement` and `HenniartCompositeFactorStatement`. The
theorems here only combine them.
