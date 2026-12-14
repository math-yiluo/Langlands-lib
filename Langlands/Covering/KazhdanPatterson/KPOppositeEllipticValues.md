# Opposite elliptic character values

`HasOppositeEllipticValues` says that the characters of two admissible linear representations are negatives of one another at every regular elliptic element whose $n$th power is regular semisimple and whose root-sum discriminant is nonzero.

`not_opposite_of_discrete` excludes this relation for two irreducible essentially square-integrable representations of positive rank in characteristic zero and $n$ nonzero. Density of the regular power locus and local constancy give opposite character distributions on elliptically supported tests. Applying `ellipticDiscreteTraceSeparation` with a singleton and coefficient $-1$ gives an equivalence. The distributions therefore agree and both vanish on these tests, contradicting separation against the empty family.

In rank two, let $X$ and $Z$ be the ends of an `IsRankTwoSpecialPair` for smooth parameters. A genuine representation lifting to $Z$ cannot also lift to an essentially square-integrable representation with the same scalar character trivial on the roots of unity, under the diagonal cocycle and Hilbert pairing assumptions of `IsKPCharacterLift.not_discrete_of_special_quotient`. Indeed `EllipticStar.common_value` identifies the two ordinary values on the indicated locus. The principal series character vanishes there, so subtraction in the short exact sequence gives the negative of the character of $X$. This would contradict the preceding result for $X$ and the other lift.

These are internal consequences of elliptic trace separation, elliptic comparison and character additivity.
