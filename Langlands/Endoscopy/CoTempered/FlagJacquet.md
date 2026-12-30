# The opposite Jacquet calculation on the selected standard summand

For the standard row in AGIKMS, Theorem 6.5.1 (p. 114), `PositiveFlag` records that the given parabolic, opposite radical and full inducing module are those of a rational dynamic parabolic with a positive inducing chart. Its constructor fixes the group, topology and actual subgroups. This permits application inside a packet with the same local model.

`PositiveFlag.adjoint` uses the inverse cocharacter to choose the opposite decomposition. Dynamic second adjointness and the positive chart calculation apply to this single decomposition. The result contains the adjunction and the separated support filtration of opposite Jacquet restriction after induction.

`SortedModel.Refined.jacquet` derives `StarMaps.JacquetData` for every operator decomposition, column and paired action on that sorted model. The split inclusion between the two coarse inducing modules gives injectivity. The ordered tensor and residual arguments provide the selected irreducible and the description of the full inducing representation. The change of values on the full induction then transports the filtration to the sorted row. This requires a positive rational flag, agreement of standard parabolics and, for odd $b$, the length bound of two and multiplicity one on the residual induction. It does not construct these local data for a packet.
