# Topology for the two adelic tensor formulas

`KPTraceCoverData.TensorTopology` collects the separation, local compactness and countability assumptions on the groups in `exists_kpTraceAdelicTensor`. The choices of measures and measurable spaces are separate. The theorem `KPTraceCoverData.tensorTopology` proves these properties for positive rank.

For adelic GL, the homeomorphism with adelic points of the general linear group scheme supplies Hausdorffness and second countability. Local compactness passes to the closed determinant norm-one subgroup. The closed embedding supported at one place, obtained by using a single index in the local embedding theorem of `KPTraceAdelicOrbit`, transfers the three properties to each local GL.

For a local cover with finite kernel and locally homeomorphic projection, the group is Hausdorff and the projection is proper. Pulling back compact neighbourhoods gives local compactness, and pulling back a countable compact cover gives sigma compactness. Lindelöfness then supplies a countable subcover by charts with second-countable images. This proves `kpTrace_local_cover_topology`.

Finally the finite central covering theorem gives the properties on the adelic extension, and `kpSplitCentreQuotient_t2Space` and `kpSplitCentreQuotient_countable_lc` give them on the quotient by the lifted split centre. The exponent hypothesis for the quotient follows from membership in the group of roots of unity.
