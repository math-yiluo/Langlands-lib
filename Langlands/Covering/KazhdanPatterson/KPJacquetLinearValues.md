# Linear character values on translated block tuples

`kpLinearValues_external` computes the character of a smooth Levi representation equivalent to an external tensor of irreducibles on scalar translates of regular semisimple tuples. The multiplier is the product of the scalars by which the respective central elements act. In particular it is independent of the regular tuple.

The proof uses admissibility from the cuspidal embedding theorem and the ordinary regular-value theorem in characteristic zero. The latter shows that the choice defining `kpLinearCharacter` is attained. Admissible Schur and left translation of distributions give the formula in each block. Specializing the external twisted character formula to identity operators multiplies the values. Equivalence transports admissibility and the local distribution identity.

`kpLinearValues_zero` uses vanishing of the distribution on the zero space to give zero as a character value everywhere.
