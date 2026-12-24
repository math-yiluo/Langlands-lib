# The two negative products in case (4c) with component-tempered input

`MixedComponentProductsFamilyStatement` gives the two `MixedMarked.Embeds` relations used in the Jacquet calculation of AGIKMS §7.6, pp. 132–137. Put $s=(t-d)/2$. The negative product starts with $m-1$ factors at $(1-d)/2$, then has one factor at each successive exponent down to $(1-d)/2-s$. The relations record the embedding on the negative line, the readings of the single Jacquet operators there and the endpoint labels after Aubert duality.

The hypotheses include `MixedStandardStatement` and `MixedInsertionStatement`. The smaller inducing occurrence has been selected in `MixedComponentSelect.FamilySelected`, and the smaller marked member and its standard data are related as in `MixedMember`. The identification of the two cuspidal labels respects equality. `FamilyFirst` identifies the induction in the packing data with this negative product in a tower of groups. Its resulting endpoint on the dual side is the selected standard quotient.

For the ambient occurrence one specifies a dual endpoint with the correct inverse image. Only if the distinguished block has different label or length strictly less than $d$ does one require `FamilySecond`, which gives the insertion model and its product coordinates. In this case the second relation goes from the assigned dual of the original marked summand to that endpoint. The hypotheses do not require the smaller mixed member to lie in a co-tempered packet.

The selection comes from a family closed under full derivatives at lengths at least two. Both products retain the ambient Jacquet operators. Their endpoints use the same selection as the packing and marking data.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
