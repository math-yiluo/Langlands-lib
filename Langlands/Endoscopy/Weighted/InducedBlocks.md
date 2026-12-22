# Measured products in the induced rows

This module treats the ordinary integrals needed inside the stable
splitting of Halleck-Dubé, arXiv:2611.26750v1, Lemma 16.14 (p. 154).
The inputs are `LeviBlock` integrals as in `LocalLeviBlock`, and the
indexing comes from `InducedCutRows`.

`InducedBlocks` holds the induced datum, the direction and metric
conditions, and one measured block on each side of the partition. Its
`value` selects the integral of the relevant block, using the measured
product for the union. `split` first applies ordinary splitting in the
induced root system and then `splitting_sum` to express the result in the
original Levi interval. It takes as input node functions equal to the
individual block integrals at each induced Levi.

An `InducedBlockFamily` supplies such pairs of blocks on all admitted
subsystems. `values` uses the top integrals of the admitting row, with
zero on unused subsystems. `values_at` proves independence of the choice
of admitting row by uniqueness of the ambient Levi.

`Compatible` requires each individual block value at a smaller Levi to
agree with the top integral on the corresponding admitted subsystem.
This condition concerns the identifications of the separately supplied
integrals. `ordinary` uses `nodeAt_admits` to make these evaluations and
proves `StableRows.Ordinary` for the resulting node functions. In
particular, the splitting of the product is a conclusion, with all zero
terms on absent ambient cuts included.
