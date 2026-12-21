# Transfer on the common Levi

The comparison between (5) and (6) in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 154, uses a factor on the simply
connected Levi. For a fixed surviving twist the same factor and the same
scalar occur in all summands indexed by the larger Levi subgroups.
`ClassDescent.factors_at` implements this passage using `classFactor`,
with a single calculation on the projected orbit. It assumes the geometric
realization of the diagram and the character data specified below.

## The moved diagram

`SurvivingClasses.diagram_source` obtains existence of a diagram at the
moved point from nonvanishing. There is a diagram at the original point.
Right conjugation multiplies its coefficient by a character value, hence
preserves nonvanishing. `LeviMatching.NeutralConjugacy` asks that the
neutral subgroups used in diagrams transform under this conjugation by
$h\mapsto g^{-1}hg$. Given this hypothesis, `neutral_source` compares
the two computations of the moved connected subgroup by composing
conjugation with the Levi inclusion. This supplies the identification
needed for the component index in `classFactor`.

## Transport and restriction to faces

`ClassDescent.ReadsPinned` describes the adjoint part of the original
coefficient. When the geometric image of a matching point is the point
of a transported pinning, it must read the specified root unit times the
inverse of the pairing at that pinning. This is a hypothesis about the
original diagram formula. It does not compare the factor with a Lie
factor or specify its transformation under the refinement character.

The theorem assumes a common central shift and an `OrbitExpansion`, a
map to the geometric adjoint space compatible with left translation,
centralization of the shifted base by the indicated group, and agreement
of the base point with the original pinning. `OrbitExpansion.pinning`
then gives the requisite agreement after transport. Injectivity of the
Levi inclusion identifies the translated point with the moved source.
The theorem also takes the torus character diagram, parameter, normalized
origins, character restriction and the explicit value of the multiplier
`OrbitEmbedding.scalar` at the base.

The Lie factor is prescribed on each row by evaluation at the image of
`scOrbitPoint` under a single equivariant map $f$ from the projected
Levi space. For a face $L$, extend $f$ along `C.embed y L` by a constant
off the image. Every class of the row comes from a refined representative,
so `C.points` and injectivity of the embedding reduce the row evaluation
to $f$ itself. The same argument applies to equivariance and the
expansion. `classFactor` now yields the formula for all refinements and
all faces. The multiplier can still depend on the twist. No assertion
that it equals one is needed here.
