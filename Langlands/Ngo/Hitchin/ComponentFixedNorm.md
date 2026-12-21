# The norm on the marked cameral component

This is a criterion for the coinvariant calculation in the proof of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3
(pp. 72–73). It uses the norm presentation underlying Lemma 6.6 of
*Fibration de Hitchin et endoscopie* (pp. 30–32). The formulation with a
common group model and lifted charts is derived here to keep track of the
classes of the marked modifications.

Fix the connected component of the normalized split cameral cover selected
by the mark. Let $G$ be its stabilizer and $K$ the power of the restricted
unit group indexed by a basis of the cocharacter lattice. In
`SplitComponent.fixedAction`, an element $g$ acts on $K$ by pullback along
the inverse deck transformation and by its matrix on cocharacters.
`fixedAction_relations` identifies the sum of the differences from the
identity with the map used to compute degrees.

Suppose a common model embeds in $K$. Assume the composite from the
centralizer has the chart characters on all regular lifts, and the composite
from $K$ is the norm followed by the inclusion of the fixed group. For a
deck-compatible chart, `fixedNorm_comparison` applies the character criterion
of `FixedNormComparison`. Étaleness and transitivity over the regular open
come from the normalized component and its geometric torsor property. The
sum of translates is the composite by `fixedNorm_inclusion`.

Over an algebraically closed field with the stated curve and smooth affine
group hypotheses, `computes_of_fixedNorm` applies `computes_of_comparison`.
It assumes right exactness on Picard components for the differences and the
norm into the common model, and bijectivity there for the centralizer map.
It identifies each marked class with the cocharacter projected to
coinvariants and transported back along the resulting isomorphism.

`exists_of_fixedNorm` derives this right exactness from an fppf quotient by
a kernel, a factorization of the differences through its neutral subgroup,
and reduction atlases for the quotient and the map to that neutral subgroup.
The geometric base curve is smooth, proper and connected, hence irreducible
and Noetherian. These properties allow `DegreeRelations.exact_of_neutral`
to compute the kernel, and the quotient atlas gives surjectivity. The common
model, chart map, bijectivity and the two atlases remain hypotheses.
