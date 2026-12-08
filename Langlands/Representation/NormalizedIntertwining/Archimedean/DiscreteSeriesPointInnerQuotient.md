# Factoring each inner reversal through the segment quotient

In the segment notation of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.5, the standard induction for the given
segment quotient has offsets \(x_i+k_i-j\). These offsets strictly decrease
with \(j\). `discreteSeriesInnerQuotientFor_of_strict` therefore uses the
strict-order case of the Langlands quotient image assertion of §I.2.
`DiscreteSeriesInnerQuotientFor` records the resulting regular normalized
presentation of each reversal and the factorization of its value as the
surjection onto the given segment quotient followed by an injection into the
reversed induction. `discreteSeriesInnerQuotient` also derives that factorization
from the assertion for weakly decreasing exponents.

The surjection has proper equivariant kernel, hence its kernel lies in
the maximal kernel of the reversal. The reversal descends along the
surjection by the linear quotient construction. Surjectivity verifies
equivariance of the resulting map on arbitrary quotient vectors.
The map is nonzero because its composite with the surjection is the
reversal, and it is injective by irreducibility of the segment quotient.
Surjectivity of the quotient map gives equality of the ranges of the
embedding and the reversal in
`DiscreteSeriesInnerQuotientFor.exists_normalizedValue_isIsomorphicToRange`.
