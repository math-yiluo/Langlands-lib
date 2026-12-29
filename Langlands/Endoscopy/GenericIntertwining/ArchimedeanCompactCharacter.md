# Compact character of a scalar inducing representation

This is a derived step for the real and complex split charts in the rank-one reduction of AGIKMS v3, Theorem 1.8.1 and §2. It uses the geometric `diagonal_mem_zero` for a minimal parabolic pair with the chart Weyl element as representative. The inducing Hilbert representation of the zero Levi must act by scalars on a nontrivial space.

`phaseDiagonal` takes a field unit to the image in the zero Levi of the special linear diagonal with first entry $x/\lVert x\rVert$. Dividing by the norm is continuous and multiplicative. Applied to the underlying Fréchet representation, `exists_units_character_of_scalar` extracts a continuous character of the field units. Since a phase already has norm one, taking the phase again leaves the diagonal unchanged. Evaluation on one nonzero vector gives the same equality for the character. On norm-one units this scalar action gives `SplitCompact` for every continuous form.

`real_compact` and `complex_compact` use `exists_realCharacterParameters` and `exists_complexCharacterParameters` at the phase. Its norm is one, so only the parity or integral weight contributes. The resulting data have exponent zero. The statements give existence of these weights and do not identify a separately specified Weil parameter.
