# Proof of the equality of gamma quotient germs

`Langlands.Endoscopy.CoTempered.virtualGamma` proves `VirtualGammaStatement`. First, the trace of a tensor product is the product of the traces by the Kronecker formula and invariance under reindexing. For a binary sum, choose a bijection of the block coordinates with the coordinates in degree $n+m$ and apply `Parameter.directSumL`. The trace formula for a block diagonal and `Parameter.SumGammaStatement` with the identity conjugating matrix give additivity of the character and multiplicativity of gamma on this sum.

Form the two sums
$$
(\delta\otimes\phi)\oplus(\delta\otimes\rho'),\qquad
(\delta\otimes\rho)\oplus(\delta\otimes\phi').
$$
Their characters agree by the virtual identity. `StandardParameter.class_eq_of_character_eq` applies `GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq` to the completely reducible actions. The resulting intertwining equivalence gives simultaneous matrix conjugacy, hence equality of the L-classes. Evaluating `Parameter.classGamma` gives equality of the two cross-products.

For both denominator factors, `Parameter.normalizedGamma_eventually_ne_zero` supplies nonvanishing off the chosen point in a sufficiently small neighborhood. Divide there to obtain equality of germs. In degree zero the two smaller representations agree because their matrices have no entries. Dividing their common tensor gamma factor by itself on the same neighborhood gives one.
