# Openness and finite level of the Whittaker tensor

These lemmas justify finite level for the rank-two test data of Kazhdan–Patterson, *Metaplectic forms*, §II.3 under the local topology hypotheses of `KPRankTwoWhittakerResidueAt`.

`isOpen_of_projection_mem_nhds_one` concerns a local homeomorphism of groups with central kernel killed by $n$. Suppose the $n$th power map sends the identity neighbourhood filter downstairs to itself. For a subgroup whose projection contains an identity neighbourhood, take a local inverse of the projection at one. For each sufficiently small element downstairs, the local inverse and any lift in the subgroup have the same $n$th power by centrality and the exponent bound. This power stays in the chart, hence is the unique lift in the chart of the corresponding power downstairs. These powers fill a neighbourhood, proving openness of the subgroup.

`isOpen_kpRankTwoWhittakerLocalLevel` applies the criterion at every finite place. At an exceptional place, a nonzero element of the given global ideal yields a multiple of the open local integer ring contained in the local ideal. This gives openness of the principal congruence subgroup downstairs. At the other places the projection contains the open integral subgroup. The power map hypothesis holds over finite completions.

`hasFiniteLevel_restrictedTensor_of_kpRankTwoWhittakerLevels` uses these open levels at finite places and injectivity neighbourhoods of the projection at infinite places. In the latter neighbourhoods a lift over the identity is the identity. The finite levels agree with the reference subgroups outside the exceptional set, so the restricted tensor finite-level criterion applies.
