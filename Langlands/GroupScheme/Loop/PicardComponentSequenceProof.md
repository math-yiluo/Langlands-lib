# Constructing the component sequence

`Langlands.GroupScheme.Loop.picardComponentSequence` proves `PicardComponentSequenceStatement`: it supplies both `HasPicardComponentSequence` for the relative identity component of $G$ and `RealizesNeutralQuotient` for that of $H$.

The proof constructs the two relative identity components by smooth existence. Their inclusions are monomorphisms, which gives commutativity, and affineness follows from the smooth discrete valuation ring theorem. The smooth affine Grassmannian theorem supplies the presentations. Connectedness of the generic fibre passes across the generic isomorphism.

`neutralComponents` gives the boundary, quotient map and component sequence. Finiteness of the kernel follows by identifying it with the range of the boundary. The theorem `componentValuation` constructs the unique lift to the target identity component and gives the component isomorphism with its boundary formula. Surjectivity of the loop class map followed by component projection proves uniqueness from the formula on loops alone.

To identify the integral subgroup, use functoriality of restriction of sections and `reductionComponent_ker` to replace neutral reduction by lifting to the target identity component. The first isomorphism theorem gives the quotient isomorphism. Both neutral inclusions are isomorphisms on the generic fibre, hence so is the lifted map. Applying `neronComponents` to it identifies the kernel on Picard points with the connected component of the identity and proves discreteness of the target. Composing the inverse of its component isomorphism with the valuation isomorphism gives the desired map from that discrete group. Surjectivity of extension proves uniqueness.
