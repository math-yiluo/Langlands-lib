# Proof by minimizing the special-fibre component count

`minimalRegularModelOfRegularModel` proves
`MinimalRegularModelOfRegularModelStatement`. Among the regular proper
models reached by a morphism of models from the given model, it chooses
one whose special fibre has the fewest irreducible components containing
two distinct points. This family contains the given model by the identity.

A morphism of regular proper models is proper, since its source is proper
and its target is separated over the base. The generic-fibre inclusions are
dense open immersions by flatness over the DVR. The morphism is surjective
because it is proper and its image contains the dense generic fibre. If its
fibres were finite, it would be quasi-finite. Regularity gives a reduced
source and a normal target. The map restricts to an open immersion on the
dense generic fibre, so the birational form of Zariski's Main Theorem makes
it an open immersion. Surjectivity would then make it an isomorphism.

A nonfinite fibre gives two distinct points related by specialization
because it is Noetherian and covered by the closures of finitely many
generic points. The two points lie over the closed point of the DVR, since the
specified generic-fibre map is the identity. Flat fibre-dimension
specialization bounds the dimension of the source special fibre by that of
the smooth generic curve, which is at most one. The induced map of special
fibres is a proper surjection between Noetherian schemes. Their spaces are
sober and T₀, so `nontrivialComponentCount_lt_of_specializes` gives a strict
decrease. Composition would reach this smaller model from the original
one, contradicting the choice of the least count.

The argument adapts the termination by component-count descent in the
Stacks Project, *Semistable Reduction*, version ed88ff78,
`stacks-project-ed88ff78-semistable-reduction` (SHA-256
`4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`),
Lemma 8.5, pp. 34–35. It uses the Library's
`isOpenImmersion_of_birational` for the quasi-finite case and
`topologicalKrullDimAt_asFiber_le_topologicalKrullDim_pullback` for the
specialization bound. [Lemma 8.5](https://stacks.math.columbia.edu/tag/0CD9)
