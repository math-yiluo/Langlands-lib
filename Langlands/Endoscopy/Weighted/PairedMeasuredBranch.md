# Measured realizations at the auxiliary places

This is a local calculation for the paired weighted identity in Halleck-Dubé, §17. The table at a simple evaluation has a particularly short description in `PairedSimpleEvaluation`. Here we construct a measured block realizing all its face values on each admitted induced root system. The construction allows independent induced data in the two families.

## Mass and first moment

For a normalized local family at an integral regular parameter with all base Levi roots units, `LocalLieFamily.mass_one_of_levi_units` computes the mass with class coefficients one. The product of the base roots has order zero. Thus the discriminant factor in `mass_eq_baseCount_of_order` is one. The single integral orbit calculation of `UnitBaseTransfer` evaluates the count at the distinguished class, so the mass is one.

At a transverse evaluation, restrict the parameter to the induced datum and choose a normalized local model over the decomposition quotient. We assume the characteristic divides neither the Weyl group order nor the order of this quotient. The root coordinates on the induced Levi still have order zero, so the mass calculation applies. The restricted transverse root, when present, has the same rational value. By `TransverseMomentProof` and `DecomposedMoment`, the first moment per unit length is $1-q^{-1}$, where $q$ is the local residue cardinality.

The projected block from `InducedPlaceWeight` therefore has mass one. Its segment term has the coefficient

$$d (1-q^{-1})\,\|\operatorname{pr}(\alpha^\vee)\|,$$

where $d$ scales the local heights and the projection uses the global fixed flat. When the indicated root is absent, the projected block has constant heights. `AuxiliarySegment` and `AuxiliaryTransverse` evaluate the block on every face in both cases. Measurability follows from that of the global block obtained by restricting the local heights.

## Paired tables

`InducedDatum.MeasuresTable` requires one measurable block for all faces of the specified row. `PairedCut.Table.Measured` imposes this on each admitted row on both sides. In the base case we use a one-point block with the given mass, which vanishes on every non-bottom face. This realizes the normalized base table without identifying it with any particular orbital measure.

`AtEvaluation.measured` uses the base or transverse calculation according to the given table. The property is closed under convolution by `InducedDatum.product_nodeAt` and measurability of block products. Induction gives the property for a list of tables, including the empty list with its mass-one point block. These results concern ordinary values and measurability. Identifying generic truncation counts with geometric traces requires additional input.
