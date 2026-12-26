# Constructing the inducing parameters

`starInducingField` proves `StarInducingFieldStatement`, the construction
of the inducing parameters in the co-tempered setting of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Corollary 6.5.2 and §7.1. The proof uses no hypotheses beyond those of the
statement: complete reducibility enters through the theorem
`completeReducibility` of `Langlands.Endoscopy.Parameter.CompleteReducibilityProof`,
and the facts about the tensor models come from
`Langlands.Endoscopy.CoTempered.StarFieldProof`.

## Transport across Weil groups

The inclusion `ground` of each index's Weil group into the ground Weil group
induces its topology: it is a subtype inclusion for unitary indices and the
identity otherwise. Since the comparison of the block models agrees with the
ground isomorphism `P.base` after this inclusion (the field
`StarFieldModels.agrees`), it is continuous in both directions.
`StarFieldModels.move` records it as a topological group isomorphism from
the Weil group of a key onto the common Weil group.

## Irreducibility

`StarFieldModels.simple_rep` shows that every catalog representative
`M.rep b` is irreducible. The block models give a linear equivalence
between the block matrix at the base key of the packet coordinates and
`M.rep b` restricted along the Weil comparison, extended by the identity on
both special linear factors. This is an equivalence of representations, so
irreducibility passes from the field `simple` of the packet coordinates to
the restriction, and from the restriction along a surjective homomorphism
to `M.rep b` itself.

## Conjugate duality

`StarFieldModels.dual_rep` shows that a block fixed by the catalog
involution `dualConj` has a conjugate self-dual representative, for the
untwisted conjugation when there is no quadratic lift and for the lift's
conjugation otherwise. The field `dual` of `BlockParameters`, together with
the equality of the two families of representatives, identifies the trace
at each argument with the trace at the inverse of its conjugate. Hence the
character of the conjugated representation equals the character of the
dual. The representative is semisimple by `completeReducibility`;
semisimplicity is preserved by duality (`semisimple_dual_iff`) and by
composing with the conjugation, which does not change the range
(`isSemisimpleRepresentation_iff_of_range_eq`). Equal characters of
semisimple representations then give an equivalence with the dual
(`equiv_of_character_eq`). Evaluating its values on a second vector gives a
bilinear form, nondegenerate because the equivalence is injective and
invariant because it intertwines. `conjugateDualityPairing` turns this
pairing into conjugate self-duality.

## The Deligne length one tensor formula

The presentation places the selected block `p.gl j` among the blocks of
the ambient parameter. Co-temperedness makes the Deligne action of its
first tensor factor trivial (`StarFieldModels.first_trivial`), so the
value of that factor at any Deligne argument equals its value on the graph
of the norm diagonal, which is `wdWeil (artinNorm P.F P.E) (M.first b)`.
This Weil representation is irreducible by `StarFieldModels.simple_weil`.

Both tensor representatives are reindexed along the equality of the first
dimension `m` with `m * 1`, keeping their traces, the tensor formula,
irreducibility and conjugate self-duality. Under this reindexing the
product index of a pair `(i, l)` with `l` in `Fin 1` reduces to `i`, and
the degree-zero symmetric power `arthurEntry 1` has sole entry one. This
proves the factorization of the first factor with Deligne length `a = 1`,
and the tensor formula for the GL representative.

## Assembling the data

A representative of the residual Arthur class is transported along
`StarFieldModels.move` at the residual key; evaluation after the forward
map cancels its inverse, which gives the trace identity for the inducing
parameter. The trace identity for the selected GL block follows from
`StarFieldModels.at_key` and the trace equality under reindexing. The
prescribed index, place, character, measure and ordinary parameter are
used verbatim, so the required equalities hold by reflexivity, and the two
tensor representatives agree with `M.first (p.gl j)` and `M.rep (p.gl j)`
up to the heterogeneous equalities produced by the reindexing.
