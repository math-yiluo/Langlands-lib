# Étale excision for torsors under an open subgroup of an affine group scheme

`Langlands.GroupScheme.FppfTorsor.etaleExcisionStatement` proves
`EtaleExcisionStatement` from `Langlands.GroupScheme.TorsorEtaleExcision`.
Write $U\to S$ for the open immersion, $D\to S$ for the étale morphism that
is an isomorphism over the reduced closed complement, and $K=U\times_S D$.
If $G$ embeds as an open subgroup of an affine group scheme $H$ over $S$,
restriction gives an equivalence between the groupoid of fppf $G$-torsors
and the groupoid of pairs of torsors over $U,D$ identified over $K$.
The proof allows arbitrary $S$ and does not assume quasi-compactness of $G$
or flatness of $H$.

## Full faithfulness

`TorsorExcisionFull` glues compatible arrows of torsors via the scheme gluing
lemma of `Langlands.AlgebraicGeometry.NisnevichSquareGluing`. On the double
intersection of the étale piece with itself, the open diagonal and the part
over $U$ cover. On the first part agreement is automatic and on the second it
follows from the common restriction over $K$. Gluing the inverse arrows gives
an isomorphism, and equivariance can be checked over the same two pieces.
Uniqueness gives faithfulness. This part works for any group scheme.

## Essential surjectivity

For a patch $B=(P,Q,e)$, `TorsorExcisionFamily` builds a sheaf of compatible
points on all tests mapping to each piece, with a simply transitive action of
$G$. The key step over $D$ is to extend a point along any second lift to $D$.
`TorsorExcisionOverlap` glues the original point on the equalizer of the lifts
with the point prescribed by $e$ over $U$. This uses the covering sieves of
`TorsorExcisionCover` and the relative point computations of
`TorsorExcisionPoints`.

`TorsorExcisionRepresent` supplies a section on the coproduct of the two total
spaces. `TorsorOpenModel` uses the embedding into $H$ to represent the sheaf
locally by an open image in the model of an affine cocycle, then glues the
representations. `TorsorExcisionEvaluation` identifies the two restrictions of
the representing scheme with the given total spaces by evaluation. Descending
properties of their projections gives an fppf structure map. Realizing the
action gives a torsor and the evaluations give equivariant isomorphisms.

It remains to check the given identification over $K$. `original_eq` shows
that two related points of the restricted global torsor project to the same
global point, by `restrictPatch_e_fst`. The two evaluations therefore come
from one family, and its defining condition makes their values related in
$B$. In `comm_of_rel`, apply preservation of this relation to the universal
point on the overlap. Uniqueness of the lifts in the pullback identifies the
two composites of the overlap diagram. Thus `patchArrow` is an arrow in the
patch groupoid, hence an isomorphism. `essSurj` uses it as the essential image
witness. The final theorem combines essential surjectivity with fullness and
faithfulness.
