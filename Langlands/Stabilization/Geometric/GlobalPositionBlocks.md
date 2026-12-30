# Stable blocks at enlarged Weyl positions

The two sides of the change of summation in Arthur, *On the transfer of distributions: weighted orbital integrals*, proof of Lemma 9.2, (9.14), pp. 91–94, use Levi data and pairs of a group datum with a Levi. For the comparison after adjoining a place in *A stable trace formula III*, §§1–2 and §9, the distribution indices must belong to the enlarged system. This module derives the block data for these two lists from the enlarged levels of `IdentityFamily`.

`Sources.Enlarged` records membership of every enlarged Levi case, agreement of the lower families with the resolved system, and inheritance of quasisplitness by Levis of a quasisplit group. `IdentityFamily.enlarged` obtains these facts from the full and Levi identity bases of the interval and the original Levi data.

For products, `LeviLists.allowed_old` uses the residual condition on the original list. `Normalization.allowed` transports it to every product position using equality of the two ranges. `Enlarged.product` takes the unique unipotent part of the corresponding case. The distinguished case is the enlarged Levi itself. A proper datum gives its quasisplit auxiliary case, which belongs to the system by closure. Coverage supplies the orbital hypotheses, while matching and toral images give the transfer inputs to `ProductData`.

For flags, `IdentityFamily.flagData` uses the distinguished block of a Levi in a quasisplit auxiliary group or, for a residual flag, of a Levi in the original quasisplit group. The normalized comparison preserves the ambient datum along the flag class. Consequently `Fibres.atMark` and `Fibres.atFlag` only need the residual condition at the marked pair.

`IdentityFamily.fibres` combines these constructions under coverage of the original and auxiliary levels, matching on system members, toral images for all the auxiliary data at the enlarged set of places and the marked residual condition. The block changes and comparisons of measured integrals are separate from these membership and coverage arguments.
