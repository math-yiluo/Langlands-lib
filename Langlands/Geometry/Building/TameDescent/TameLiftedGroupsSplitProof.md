# Positive-depth descent in unramified lifts over a tame splitting extension

`tameLiftedGroupsSplit` proves `TameLiftedGroupsSplitStatement` by applying
`tameLiftedGroupsSplit_of_splitWeilTorusDepth` to `splitWeilTorusDepth`.
The latter theorem compares the intrinsic minimal congruent subgroups
on a split upper torus and a presentation of its Weil restriction.
The Weil restriction need not be split over the lower field.
This is a comparison in two independently chosen apartment lifts. The
extension `l/F` of local fields is tame Galois of ramification index `e`,
and the upper group `G_l` admits a split maximal torus. The chosen tower of
maximal unramified fields `L/K` is cyclic Galois of degree `e`, with the
same scaling of the normalized orders.

## Preimage

Write the lower point as `g • x` and its image as `h • z` in the two local
apartments. The tower identification is

$$
 f : (G_l)_L \simeq G_L \simeq (G_K)_L.
$$

`tameLiftedEmbedding` supplies invariance of the upper order, the lifted
Galois chart action and compatibility with the given embedding. In
`compare_at_iso` the argument is made for any `f` with this compatibility.
`TameWeil.split_of_baseChange_iso` carries the split maximal torus of `G_l`
to `(G_K)_L`. Now the hypothesis on split upper tori applies in
`TameWeil.embeddingSplit` with `d = e`. Positivity of `e` follows from the
field degree, and that degree is prime to the residue characteristic.

The resulting embedding is equivariant, has image the fixed points and
maps charts affinely. Compatibility identifies its image of the lower
lift with the chosen upper lift of `h • z`. Its own apartment description
of this point can use a different translate. `same_point` uses conjugation
equivariance at the same building point to identify the translated
subgroups. `at_lift` then combines conjugation by the upper translate with
`f` and rewrites the lower conjugation as the map of an inner automorphism.
The preimage identity holds for the maps in `TameLiftedGroupsSplitStatement`.
The final application uses `apply_at_iso` to keep the two predicates on the
isomorphism abstract while substituting the canonical tower identification.

## Stability

The image of the given embedding is the Galois fixed locus. Hence the
chosen upper translate is fixed. `liftedGroupStability` applies directly to
that translate and its lift at depth `e r`, supplying the second conjunct
independently of the depth comparison.

This derives the split case of the comparison motivated by Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §§9.8.2 and 12.9.1,
Theorem 12.9.2 and Proposition 12.9.4 (pp. 463–465). The group on the upper
side uses its own minimal congruent filtration. The passage from the Weil
restriction to this filtration uses the split centralizer calculation in
`SplitTameWeilEmbedding`.
