# Vanishing of a continuous pairing by finite centre shift separation

`dense_exists_mem_ideal_shift_eq_one` gives a dense set of parameters at which the
shifted image of the cofinite ideal contains the identity. At a parameter off the
finite set of bad shift values, comaximality writes \(1=z+w\) with \(z\) in the
cofinite ideal and \(w\) in the shifted kernel. Applying the shifted map gives
the required image for \(z\).

`Langlands.Algebra.finiteCenterShiftPairing` proves vanishing of a continuous coefficient at the identity. Each parameter gives a complex-linear pairing functional on the source centre. It vanishes on a fixed cofinite ideal and on the kernel of the shifted coefficient map. The shift of one element of the Levi centre must be a nonzero real-linear function of the parameter.

The finite-centre separation theorem gives finitely many possible exceptional shift values. Outside them, the source ideal extends to the unit ideal in the finite-dimensional coefficient algebra. The coefficient map is integral because its composition with the scalar map is integral. After adjoining its kernel to the source ideal, the lying-over criterion pulls the unit-ideal identity back to the source centre. Thus the identity decomposes as a sum of an element of the original ideal and an element of the kernel. The pairing vanishes on both summands.

Along any affine line with nonzero shift direction, avoiding the finitely many exceptional shift values removes finitely many real parameters. Their complement is dense on the line, so the admissible shifts form a dense locus in the parameter space. Continuity then proves vanishing of the identity coefficient at every parameter. This is the vanishing argument used in Delorme's orthogonality proof. [Delorme, *On the spectral theorem of Langlands*, §4, (4.6)](https://doi.org/10.1016/j.aim.2023.109107).
