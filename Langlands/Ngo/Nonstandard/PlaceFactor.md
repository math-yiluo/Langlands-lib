# Local factors for the reverse comparison

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.8 reverses the local and global argument of §8.8.7, following §8.7. For this direction several places can contribute simultaneously. The local factor carries part of the global neutral order in addition to the stable mass of the twisted quotient.

## Product of normalized factors

A `PlaceFactor` consists of a finite groupoid $C$ and a finite set $B$. Its mass is

$$
   |B|\sum_{[x]\in\pi_0 C}\frac{1}{|\operatorname{Aut}(x)|}.
$$

For a finite family of such factors `PlaceFactor.stableCard_pi` uses [multiplicativity of weighted cardinality](../../CategoryTheory/GroupoidPiProof.md) for constant unit weights. Their product weight is again one. In `PlaceFactor.prod_mass`, the remaining product of orders is the cardinality of the dependent product of the sets $B$. This calculation includes an empty family.

## Local Lie data

For a [Picard model with extension data](LieDescent.md), `Extensions.placeFactor` takes $C$ to be its twisted Picard quotient and $B$ the fixed points in the kernel of the component projection. The [degree-one mass formula](PicardPowers.md) identifies the displayed mass with the original normalized degree-one count.

`PairedPlace` bundles the local field, paired root and cameral data, Lie orbits, Picard models and neutral kernel hypotheses of [neutral descent](NeutralDescent.md), with the same good characteristic, common action, paired twist and regularity assumptions. Its projections `left` and `right` are the factors just constructed. Its predicate `Matches` asserts the paired stable Lie integral identity for every matching pair of Haar measures. Applying `matchedLieIntegrals_iff_mass_one` and rewriting both masses gives `PairedPlace.matches_iff`, the equivalence of this identity and equality of the normalized factors. The local identity itself remains a hypothesis when using this implication in a global product.
