# Restriction under change of auxiliary data

MW, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.5, p. 335 glues the restrictions on auxiliary spaces to a map on stable test spaces. `FibreChangeStatement` formulates the pairwise compatibility needed for this gluing and its dual on stable geometric distributions.

For an `AuxiliaryFibre` the restriction \(r\) is characterized by its effect on all regular stable evaluations. Its transpose carries stable distributions supported on finitely many rational orbits downstairs to distributions with the same finiteness property in the ambient space. The pair consisting of this restriction and its transpose exists and is unique.

Consider two presentations of the fibre with a change \(L\) of the smaller auxiliary data and a change \(R\) of the ambient data. `FibreChange` asks that the maps downstairs commute with the two inclusions, and that the ambient multiplier restrict to the smaller multiplier on pairs of lifts of corresponding points. Given the descent laws defining the quotient identifications, one has \(Lr_1=r_2R\). Dually \(r_1^*L^*=R^*r_2^*\) on stable geometric distributions. This criterion assumes the two auxiliary changes with their compatibility on points. It compares their actual quotient maps.
