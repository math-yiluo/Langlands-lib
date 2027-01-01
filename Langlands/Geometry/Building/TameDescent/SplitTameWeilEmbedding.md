# The scaled Weil embedding for a split upper group

`TameWeil.embeddingSplit` constructs an equivariant injection of reduced
buildings with image the Galois fixed points. It supplies affine charts and
compares the translated groups at all positive depths in these charts. Write
`K` and `L` for the maximal unramified fields of `F` and `l`. Here `L/K` is
cyclic Galois of degree prime to the residue characteristic, the upper order
is Galois invariant, and its restriction to `K` is `d` times the lower order
for a positive integer `d`.

For the connected reductive group `G` over `K`, the scalar extension
`J = G_L` must admit a split maximal torus. The upper building can use a
presentation `f : Q ≅ J`. The depth hypothesis for tori compares the minimal
congruent subgroups at `r` and `d r` via the Weil rational point equivalence
for **split tori over `L`**, allowing an arbitrary presentation of the Weil
restriction over `K`.

## The centralizer used by the chart

`split_of_baseChange_iso` transports a split maximal torus through a field
extension and an isomorphism of the ambient group. Splitting is preserved by
base change and `maximalTorusBaseChange` preserves algebraic maximality.

In `split_centralizer`, the given split maximal torus is maximal among split
tori. By `maximalSplitTorusConjugacy`, the maximal split torus of any chart
is conjugate to it. Transporting algebraic maximality along the conjugating
automorphism and the torus isomorphism proves that this chart torus is also
maximal among all tori. By `maximalTorusCentralizer` it represents its own
centralizer. Uniqueness of the representing group therefore identifies the
centralizer with a split torus.

## Scaling and descent

The proof specializes the construction in `TameWeilEmbeddingProof`, based on
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
9.11.1(1) (pp. 385–386) and §12.9.1 through Proposition 12.9.4 (pp. 463–465).
For the Weil restriction of `J`, take a building datum `A`. Evaluating its
maximal split torus gives a maximal split torus in `J`. The associated upper
datum `D` has a split centralizer by the preceding argument. The isomorphism
`centralizerIso` identifies the centralizer of `A` with the Weil restriction
of that of `D`, compatibly with inclusion. Thus `scaledSplit` can use the
split torus hypothesis on these centralizers. Naturality of evaluation
identifies their images. The complementary root subgroup calculation is
`integerWeilChart`, with the same factor `d`. Taking the join gives the
required equality for the full groups in the two charts.

`alongIso` changes the presentation to `Q` with a compensating translation.
`pullAction` carries the Galois chart action back to the Weil building.
`cyclicWeilDescent` supplies the fixed-point embedding and the preimage
and stability conclusions for the groups on that building. Composition
with the chart equivalences gives the claimed injection and its affine
charts. Finally `conjMap` accounts for the translation, and `transfer`
transports the two subgroup identities by evaluation using the Galois
action and the unit of Weil restriction on rational points.
