# Proof of the weighted Lie comparison

`lieComparison` proves [`LieComparisonStatement`](LieComparison.md),
the comparison of the trivial-datum weighted Lie class sums in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.7,
pp. 157–158. The proof specializes the weighted partition
[`classSum`](ClassSumProof.md) to the two `lieClassSum` values. Write
\(f(b)=z+d(b)\) for the map of Lie algebras and \(j\) for the group map.

## Classes and the partition

Apply [`stableClasses`](StableClassesProof.md) to both stable models.
It gives rational class representatives on both sides, with the
covering Levi equal to the inverse image of the ambient Levi by
`preimage`. Under the regularity hypothesis of `Comparison` it places
every ambient stabilizer of a representative in the ambient Levi. The
projection hypothesis makes \(f\) injective and carries the covering
locus onto the ambient locus. The covering action commutes with \(f\):
the image of \(j\) fixes \(z\), the ambient group acts by Lie
automorphisms, and \(d\) intertwines the two actions. [`classPartition`](ClassPartitionProof.md) now gives
a `ClassAssignment`, which assigns to each covering class an ambient
class and a Levi conjugator, and identifies the stabilizers over each
ambient class.

## Measures, vertices and integrability

These stabilizer identifications supply the premise of
`MatchingMeasures`, hence `MatchedHaar` data for every covering class
over every ambient class. Every ambient class has at least one covering
class above it, obtained by applying the partition to the identity
coset. The matched Haar data of that class make the ambient quotient
measure regular, hence locally finite. The same identifications put the
covering stabilizers in the covering Levi, by the preimage condition.

[`iwasawaVertices`](IwasawaVerticesProof.md) therefore applies to both
families of projected vertices. Its exact transport under the Levi
conjugator and \(j\) makes the translation required by `classSum` zero.
Its right invariance under the maximal compact subgroup, with the
compact open test set and the closed ambient orbit, gives integrability
of every ambient integrand by the second part of
[`lieFactors`](LieFactorsProof.md).

## Discriminants

Injectivity of \(f\) implies that of \(d\). For a covering class with
assigned ambient class and Levi conjugator \(a\), the automorphism of
the ambient Lie algebra given by the action of \(a^{-1}\) carries the
ambient representative to \(f\) of the covering representative. The
first part of `lieFactors` therefore identifies the two
`lieDiscriminant` values, hence the two square-root factors
`lieDiscriminantFactor`.

## Conclusion

Take the ambient square-root discriminant as the coefficient of each
ambient class in `classSum`. On each covering class replace it by the
equal covering factor. Since `weightedLieIntegral` is this factor times
the Arthur integral, both sides become the two `lieClassSum` values with
coefficient one, which are the values compared in the statement.
