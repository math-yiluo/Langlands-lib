# Normalization on the compact part of an inversion subgroup

For a lift $a$, write $Y$ for its inversion subgroup and $d$ for `inversionDimension a`. `LevelMass` requires the measure of $Y\cap K$ to equal $\mu(\mathcal O)^d$ for the prescribed additive scalar measure $\mu$. This gives a way to compare the measures used in the intertwining integrals of AGIKMS v3, §§2.1–2.3, without referring to the ordering of the scalar entries.

For a chart using integral scalar tests and the correct total count, `EntryChart.level_mass` computes this value by taking the preimage of the level and multiplying the scalar masses. The level is compact by the chart, open by the point inclusion and contains the identity. Haar uniqueness on the second-countable locally compact inversion subgroup then gives `EntryChart.measure_eq` for any Haar measure with the specified mass.

`CompactModel.IntegralLift.integrates_iff_radical` converts the smooth weak integral in homogeneous coordinates to the radical integral against such a Haar measure. The proof groups all coordinates into a single finite block, compares the two Haar measures and applies the change of variables for a measurable equivalence. The compact-level formula must still be checked for a separately prescribed measure. No hypothesis that the scalar measure assigns mass one to the ring of integers is used.
