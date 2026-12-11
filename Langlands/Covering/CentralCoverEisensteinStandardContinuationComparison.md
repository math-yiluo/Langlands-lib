# Continued Eisenstein comparison for a standard pair

`coverEisensteinStandardContinuationComparison` starts with one covering
inducing section and a finite meromorphic expansion of its regular
intertwiner. In any source coordinate chart it constructs a meromorphic
continuation agreeing with the regular source series. On a common open
dense domain where the target parameter is sufficiently regular, this
continuation equals the weighted sum of the regular target series.

The proof takes the source and target continuations with local Fréchet
values. It uses the Weyl parameter equivalence to put all their domains in
the given chart and intersects these domains with the coefficient domain.
Multiplication by the target height power converts the normalized
intertwiner into the raw quotient integral in the cuspidal tests. The
regular target comparison then applies and the regular identifications
replace the target continuations with their series.

This implements the standard chamber step in Bernstein and Lapid,
*On the meromorphic continuation of Eisenstein series*, §6.4 and
Theorem 2.3(4). [Journal article](https://doi.org/10.1090/jams/1020)
