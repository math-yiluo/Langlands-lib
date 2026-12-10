# Length additivity for the coarse segment reversal

`segmentReversal_mul_length_of_parameter_gap` shows that condition (a) of
Mœglin and Waldspurger §I.11, with `ε ≤ 1`, rules out a cancelled inversion
in `w * w'`, where `w` is the reversal inside each segment. A pair cancelled
by `w` would have to be in the same segment and occur in reverse copy order
in the source of `w'`. Its parameter gap would then be at most `−1`, by the
unit spacing of consecutive copies. Applying the product formula for
inversions to the constant additive weight one gives the equality of lengths.

`LengthAdditiveNormalizedCocycleFor` expresses the cocycle of MW §I.1 (1) on
length-additive pairs for irreducible admissible blocks.
`complexNormalizedCocycleAt_of_lengthAdditive` composes the two normalized
presentations at a common regular parameter. The unnormalized composition
and the factor product give a normalized presentation of the product
permutation. Uniqueness of normalized presentations then gives the cleared
identity everywhere. The parameter uniqueness and permutation laws for the
pair factors supply the hypotheses in the complex field.

The source is Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §I.1 (1), printed p. 607, and §I.11,
printed pp. 640–643.
