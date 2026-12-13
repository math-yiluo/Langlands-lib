# Twisted duality of special heads

For a smooth representation $P$ let $P^\star=\nu P^\vee$, where the dual is smooth and $\nu$ is the normalized absolute determinant. The module defines `shiftedContragr` on actual representations and `dualShift` on cuspidal data. It combines the segment reversal argument of the p-adic `SegmentHeadContragredient` and `SegmentHeadProductContragredient` modules with the all-field identities in `CuspidalProductContragredient`.

## Segments and truncations

The identity $(\nu^a\rho)^\vee=\nu^{-a}\rho^\vee$ and involutivity of cuspidal duality imply $(\rho^\star)^\star=\rho$. For a segment $\Delta$ of length $m$, `Segment.twistedDual` has the same length and base $(\operatorname{last}\Delta)^\star$. Its member of index $i$ is the transform of member $m-1-i$ of $\Delta$. This proves involutivity, identifies the new support with the image of the old one and exchanges the two endpoints. Consequently transforming a terminal truncation gives an initial truncation, including the empty case.

## The actual heads

For a supplied head $P$, dualizing its defining quotient and twisting gives an injection of $P^\star$ into the transformed increasing induction. By `nonempty_twistedDual_cuspidalProductEquiv` this ambient representation is the normalized induction of the transformed factors in their original order. The member formula identifies their classes with the decreasing family for the transformed segment. `cuspidalProductInducedIsoOfRepresented` handles the choice of actual supercuspidal representatives.

Admissibility of $P$ and smooth duality give irreducibility of $P^\star$, since a scalar twist preserves irreducibility. Choose a head of the transformed segment by `segmentHeadExistence`. By `segmentOppositeEndpoints` this is the strong irreducible socle of the decreasing induction. The injection therefore identifies $P^\star$ with that socle, and the same endpoint theorem makes it a head. This proves `shiftedContragr_head` for the supplied representation itself.

## Products and subquotients

`SegmentProductDatum.twistedDual` transforms each segment and its block with the labels fixed. The admissibility of the irreducible blocks allows `nonempty_contragredient_productEquiv` to identify the smooth dual of the product with the product of their smooth duals. `nonempty_twist_productEquiv` then distributes the twist.

A subquotient is given by an injection into the product and a surjection from the same intermediate object onto the subquotient. Dualizing reverses the arrows, with surjectivity of restriction of smooth functionals supplied by compact open cofinality. Twisting preserves the underlying maps. The resulting subobject of a quotient is a subquotient by taking its preimage. Transport along the product isomorphism gives `twistedDual_subquotient`.
