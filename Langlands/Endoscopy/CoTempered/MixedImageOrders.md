# Ordering the Jacquet row using the pair induction

`MixedImageOrdersStatement` is the form of the [order construction](MixedHeadOrders.md) for the [segment on the pair induction](PairOccurrence/MixedSelectionTable.md). It prepares the Jacquet calculation used in [AGIKMS §7.6, step (c), pp. 132–136](https://arxiv.org/abs/2410.13504v3), with the even tail of Theorem C.4.4(2), pp. 175–176.

Fix case (4c), coordinates, the mixed pair $P$, selection data $D$ on the two rows of a diagonal presentation, the Jacquet data, scope and Weil family. Assume the results in `MixedImageOrders.Lemmas`, standard range, binary temperedness, packet and component-tempered inputs at the original group, and the order results and models on the prepared inputs. `MixedImageOrders.Geometry` specifies the two rank changes, temperedness of the starting key, the residual series, the component selection system, the segment at the occurrence of $D$ and commutation one step beyond the higher string.

In this segment the local model for the two singleton powers is required only if the member with two copies occurs in the full pair induction from the stripped member. This condition is on the column before restriction to the family.

The conclusion supplies a prepared row with tempered residual packet, uniqueness of the selected family member in the sense of `Subsingleton`, and a component order. For each realization of the original counts and each choice of dual counts with the specified images, one also gets linked diagrams.
