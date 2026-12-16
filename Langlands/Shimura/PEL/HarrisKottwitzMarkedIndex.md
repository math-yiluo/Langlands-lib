# Regular index of a marked fixed point

`MarkedFixedPoint.inClass` lifts a fixed point with a marking for the primitive coherent realization `fixedPointDieudonne` to the regular fibre and the isogeny class of the reference datum. `MarkedFixedPoint.frame` retains the same rational isomorphism, polarization multiplier, level orbit and lattice equations.

The key step is `MarkedFixedPoint.index_eq`. By `fixedPointRegularIndex_eq_iff` we must compare the three entries of the prescribed representative with those of `fixedPointCMData`. The rational and away comparisons come from `HarrisKottwitzMarkedFixedPoint`.

For the twisted entry use the primitive frame of the fixed tuple at its own entry, with identity conjugator. The equality `traitCMTriple_period` identifies its period with the test degree. Pull back the prescribed crystalline frame by the marking to the same virtual object. The polarization of this frame is the original one multiplied by the rational unit of the marking. Both triples have matching norms, so `PairedFrame.twisted_of_matching` in `HarrisKottwitzMarkedCrystalConjugacy` gives the required twisted conjugacy. This argument establishes fibre membership before introducing the isogeny class subtype. The marking itself witnesses the remaining isogeny condition.
