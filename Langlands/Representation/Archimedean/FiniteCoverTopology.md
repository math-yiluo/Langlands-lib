# Local compactness and countability of finite central covers

`IsFiniteCentralCover.localChart` chooses an open partial homeomorphism whose source contains a specified point and whose forward map agrees with the covering map. `IsFiniteCentralCover.locallyCompactSpace` takes a compact neighborhood in this chart and maps it back to the total space.

`IsFiniteCentralCover.secondCountableTopology` assumes a sigma-compact, second-countable base. Properness makes the inverse images of a countable compact cover compact. The total space is then Lindelöf, so countably many open covering charts cover it. Each chart is second countable because it is homeomorphic to an open subspace of the base.

`RealReductiveGroup.isCompact_coverMaximalCompact` applies properness to the maximal compact subgroup. `ParabolicPair.locallyCompactSpace_coverContractingParabolic` uses the closedness of the lifted contracting parabolic. For a minimal pair, `ParabolicPair.isCompact_coverM_comap_coverMaximalCompact` pulls the closed lifted Levi back to the compact lifted maximal compact. The compactness of the lifted Levi follows from `ParabolicPair.isCompact_coverM_of_minimal`.
