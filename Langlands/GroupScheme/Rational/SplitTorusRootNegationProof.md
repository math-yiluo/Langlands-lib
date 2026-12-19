# Negation stability of the roots of an arbitrary split torus: proof

`Langlands.GroupScheme.splitTorusRootNegation` proves exactly
`Langlands.GroupScheme.SplitTorusRootNegationStatement.{u}`. For every field
`k : Type u`, connected reductive group scheme `G` over `Spec k`, commutative
group scheme `T` whose underlying group is a split torus, and homomorphism
`i : T.toGrp ⟶ G`, it proves `∀ α ∈ relativeRoots i, -α ∈ relativeRoots i`.
No closed-immersion or maximality hypothesis on `i` is used. The theorem has
no premises.

## Implemented proof

**Closed split subtori.** The helper
`neg_mem_relativeRoots_of_isSplitSubtorus` proves negation stability for a
split subtorus `i` (`IsSplitSubtorus i`: `T` is a split torus and `i` is a
closed subgroup). Its proof repeats the proof of the published
`relativeRootNegation` (`Rational/RelativeRootNegationProof`), which uses
its maximal-split-torus hypothesis only through these two components:

- `exists_maximalTorus_extension_of_finiteType` puts `T` inside a maximal
  torus `M` of `G`, and the `IsTorus` witness of `M` gives a field extension
  `K` splitting `M`;
- `connectedReductiveFieldExtensionStatement` and `maximalTorusBaseChange`
  keep `G` connected reductive and `M` maximal over `K`;
- `neg_mem_roots_of_split_maximalTorus` gives opposite roots for the split
  maximal torus `M_K`;
- `roots_negation_of_splittingField_restriction`
  (`Rational/AbsoluteRootRestriction`) descends them to the roots of `T`.

**Arbitrary homomorphisms.** For the theorem itself, the published
`IsSplitTorus.dominantFactorization` (`Rational/SplitTorusImageDominant`)
factors `i` as `factor ≫ inclusion`, where `inclusion` is a split subtorus of
`G`. The helper gives negation stability for the roots of `inclusion`. The
published `neg_mem_roots_comp` (`Torus/WeightRestriction`) transfers negation
stability along the restriction of characters by `factor` to the roots of
`factor ≫ inclusion = i`. The sets `relativeRoots i` and `roots i` are
definitionally equal.

## Provenance and dependencies

This is an internal derived proof from the published results named above;
its closed-subtorus helper repeats the implemented proof of
`relativeRootNegation` with the weaker hypothesis. The statement records the
mathematical origin: Kaletha–Prasad, Section 2.6(b), for maximal split tori,
and restriction of roots along the image of a split torus for the general
case.
