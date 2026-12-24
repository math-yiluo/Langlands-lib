# The inducing occurrence and the negative standard module with component-tempered input

`MixedComponentSourceFamilyStatement` combines the choice of inducing occurrence with the negative embedding in case (4c) of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–135. This is a derived step toward constructing the smaller marked summand.

Fix the pair of presentations from `MixedKeys.Pair`, counts for the first presentation, its realization and the existence inputs for the standard modules. Use a common block trace catalog, the standard range and the trace identification of the new inducing Arthur parameter in the original Weil coordinates. The packet hypotheses are `LocalIndependenceStatement`, `PacketInput` at the original ambient group and tempered membership for the diagonal parameter on the smaller residual group.

In addition to the comparison and Jacquet data in `MixedComponentSelect.FamilyInput` and vanishing outside the block support, assume `MixedComponentSource.FamilyOrder` for each possible selection. It specifies the smaller standard module and its parameter coordinates, a family of inductions with transpositions, a first-exponent Jacquet test and the projection for the negative word. It also supplies the stopping condition, segment comparison, ordered realizations and uniqueness used to recover standard modules. The first-exponent test says that an embedding with initial singleton at index $j+1$ forces the negative Jacquet operator at length $d+2(j+1)$ to be nonzero.

The conclusion supplies a selection and `MixedMember.Input` at its inducing occurrence, retaining the original dimensions, the given Weil representations and the specified Arthur parameter. In particular the negative embedding and the exclusion of larger initial indices hold for the chosen family. The hypotheses leave the construction of the projections and the comparison of ordered inductions separate.

The fiber condition in `MixedComponentSelect.FamilyInput` only covers base labels in the given family. The even rule and the closure of the family under derivatives keep the selected label in its domain.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
