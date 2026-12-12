# Comparison of idèle norms and arithmetic Artin symbols

`Langlands.ClassFieldTheory.Global.Artin.ideleNormArtinComparison` proves
`IdeleNormArtinComparison`. For the idèle norm, the proof compares the
coordinates of units of the adele ring. The finite and infinite coordinates
are products of local determinant norms. The bijections between the two
index types identify a place over a given place with a place whose
restriction is the given place. The corresponding domains and local norms
agree in each factor.

Quotient induction passes the comparison to idèle class groups.
`arithmeticFiniteArtin_ker_ideleClassNorm` uses this comparison to carry
the norm image in the global reciprocity kernel formula to the actual idèle
class group. `arithmeticFiniteArtin_norm_restriction` transports
`globalIdeleClassArtinMonoidHom_norm_restriction` through the same comparison
and inverts the two Artin symbols to obtain arithmetic normalization.
