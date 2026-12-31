# Transport at nonzero semisimple weight

`RawInvariant.AgreesOver` compares two realized rows in the same
simultaneous rational class meeting the chosen levels. For a fixed
semisimple image it requires equality of their masses whenever the first
row has nonzero semisimple weight. The mass includes the reciprocal
central-unit stabilizer order from James Arthur, *A stable trace formula I.
General expansions*, (2.6), p. 30, and the ratio of orbital distributions.
The weight restriction comes from the outer sum in *A stable trace formula
II. Global descent*, (1.4), pp. 12–13. The predicate is an internal
sufficient hypothesis for the transport argument.

`ProjectsOver.agreesOver` follows because a nonzero weight implies
ellipticity, so the projection at the first row's label determines masses
in that class. `AgreesOver.rescale` restores both rows to the original
basis. Their labels agree, so the same unit multiplies each mass and
cancels. `AgreesOver.onBlocks` relabels the rows using preservation of
orbital distributions under block assembly.

`RawComparison.preserves_of_agrees` uses the level condition of the
descendant and ellipticity to prove that the common semisimple weight is
nonzero. Two unipotent indices related by the prescribed conjugation give
the same simultaneous rational class. For each index the raw comparison
supplies the measures and normalization needed to turn the raw summand into
an ambient row mass. Equality of the masses now gives equality of raw
coefficients after cancellation of equal multiplicities, equal orbital
ratios and the common weight. The normalized orbital distributions
transform by the transport law for constant ratios on component orbits.

`MeasuredOrbit.rows_of_agrees` applies this argument in the rescaled,
assembled block. It chooses ratios constant on component orbits and replaces
the descendant levels at the distinguished component by those induced from
the lift. The unipotent raw source gives projection at the new levels.
Together with the ordinary measured pair descent these data yield complete
rows via `sliceRows`. The result assumes the indicated descendant inputs
and level hypotheses. It requires no projection of the ambient coefficient
family.
