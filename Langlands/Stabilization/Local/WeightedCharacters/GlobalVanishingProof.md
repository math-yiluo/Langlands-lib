# Proof of global vanishing

`globalVanishing` proves `GlobalVanishingStatement`: the vanishing of the
global endoscopic weighted character in the nonrelevant case of the first
proposition and in the second proposition of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.9,
pp. 1202–1203. Both cases apply the lemma of X.4.7 to the inner sums (5),
and the proof imports `placeVanishing` (module `PlaceVanishingProof`) and
`globalExpansion` (module `GlobalExpansionProof`).

## One tensor

The private lemma `tensor_vanishes` shows that for a single vector `row`
satisfying `NonrelevantTensor wt row` the weighted sum
$\sum_j \mathrm{wt}_j \cdot \mathrm{row}_j$ is zero. It treats the two
constructors.

* For `atPlace` the right-hand side is the first part of `placeVanishing`,
  the vanishing of `PlaceCharacter.endoscopic`. After unfolding it and
  `CentreTranslates.sum`, `Fintype.sum_of_injective` along the injection
  `lift` identifies the two sums: the hypothesis `weights` matches the
  summands on the image of `lift`, and the hypothesis `support` makes the
  summands outside the image zero.
* For `auxiliary` the same argument applies to
  `AuxiliaryCharacter.endoscopic`, whose vanishing is the second part of
  `placeVanishing`, used with the `AuxiliaryDescentStatement` that
  `GlobalVanishingStatement` assumes.

## The span

The private lemma `span_vanishes` extends this to every vector in the
complex span of such tensors, by `Submodule.span_induction`: the weighted
sum is additive and homogeneous in the vector, and it vanishes on the zero
vector.

## The global step

For each intermediate datum `l`, lower translate `z` and almost every
relative twist `h`, the hypothesis of the statement puts the row indexed by
`D.upper l z` in that span. Unfolding `GlobalExpansion.mid` and rewriting
its sum over `D.upper l z` as a sum over the corresponding subtype, the
lemma `span_vanishes` gives `D.mid l z h f = 0` almost everywhere. This is
the first conclusion.

For the second, the expansion part of `globalExpansion` writes
`D.endoscopic B d μ f` as the sum over `l` and `z` of constant multiples of
the integrals of `GlobalExpansion.term`. Since `GlobalExpansion.term` is
`B.weight d l z h * D.mid l z h f`, each integrand is almost everywhere
zero, so each integral is zero by `integral_congr_ae` and `integral_zero`,
and the sum vanishes.
