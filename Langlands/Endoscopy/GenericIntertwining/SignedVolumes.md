# Root volumes for signed maximal moves

AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§1, “Groups”, fixes the measures on torus-stable subgroups of the
unipotent radical using the splitting and the self-dual measure. In
§2.3 the decomposition of the root spaces underlies the factorization
of the operators of §1.7. This module gives a sufficient measure criterion
for one such factorization in a second countable, locally compact,
Hausdorff nonarchimedean group.

`RootBoxes` assigns a σ-finite measured space and a measurable set of
finite positive volume to each root index. One index may collect several
field coordinates. A `Chart` parametrizes one quotient surjectively by
representatives, pushes the product measure to the given measure and
pulls a specified patch back to the product of the boxes. These are
hypotheses to verify in any particular group, including the identification
of the measures with those fixed by the splitting.

`Chart.volume` computes the patch volume by the product measure formula.
For an open patch containing the identity coset, right invariance gives
local finiteness by translating this patch. `Chart.probability_of_empty`
computes the total mass when the index set is empty.

`LiftProduct.Split.calibrated_of_boxes` takes three charts on the patches
of `WeylCosetChart` for the old inversions, the new root, and the full
inversions. The first representatives lie in the overlap, which gives the
middle radical factorization. Inserting the new root into the product
gives the required volume equality with each individual box volume
retained. The comparison of invariant measures then constructs a
measure-preserving product chart, even when the input charts are chosen
independently. The proof uses the kernel inclusion, compact containment
in the last radical, right invariance, closedness of the initial Levi and
the three integral formulas as hypotheses.
