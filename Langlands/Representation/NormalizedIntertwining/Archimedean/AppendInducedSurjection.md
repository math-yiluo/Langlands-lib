# Exactness after adjoining a last block

`AppendInducedSurjectionStatement` says that a surjective intertwiner between
normalized inductions is preserved by adjoining a common terminal coefficient
and complex exponent. It applies over the real and complex fields, with
admissibility for the fixed coefficient and every inducing block on each side.

The proof uses exactness in stages from `RefinementSurjections`. The first
outer block is refined by the source or target inducing data, and the second
has a one-block refinement with the fixed coefficient. Both outer exponents
are zero. The inner intertwiners are the given surjection on the first block
and the identity on the second block with its prescribed exponent. Flattening
recovers the original data followed by the terminal block, with the original
labels included by `Fin.castSucc` and the terminal label sent to `Fin.last`.
Transport along these identifications gives `appendInducedSurjection`.
