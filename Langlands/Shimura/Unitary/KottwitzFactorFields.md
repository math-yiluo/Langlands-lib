# Local fields in the chart factorization

These lemmas give the field data used to compare integral subgroups in the scalar extension of the chart, in the setting of Clozel (1990), §6.1, pp. 282–285.

`chartFactorField` regards a finite field extension of the chart base as an extension of the usual p-adic field using the identification of the rational completion. The canonical topology gives a continuous scalar map by composition. The finite dimensional module topology theorem identifies this topology over the chart base as well.

If all geometric evaluations are fixed by inertia, choose an embedding into the algebraic closure and apply the inertia criterion. The ramification index is one, hence the rational prime is a uniformizer for `chartFactorData`.

`valuation_map_of_uniformizer` treats a continuous field embedding whose image contains a uniformizer. Its pulled back valuation has the same integral elements as the source valuation. Powers of a preimage of the uniformizer give all nonzero values, so both valuations are surjective onto the discrete value group with zero. Uniqueness of the surjective normalization gives equality.
