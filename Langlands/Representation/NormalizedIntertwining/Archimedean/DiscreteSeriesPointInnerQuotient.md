# Factoring each inner reversal through the segment quotient

In the segment notation of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.5, the standard induction for the given
segment quotient has offsets \(x_i+k_i-j\). `DiscreteSeriesInnerQuotientStatement`
uses the Langlands quotient image assertion of §I.2 for this ordered
induction. It obtains a regular normalized presentation of each reversal
and factors its value as the surjection onto the given segment quotient
followed by an injection into the reversed induction.

The surjection has proper equivariant kernel, hence its kernel lies in
the maximal kernel of the reversal. The reversal descends along the
surjection by the linear quotient construction. Surjectivity verifies
equivariance of the resulting map on arbitrary quotient vectors.
The map is nonzero because its composite with the surjection is the
reversal, and it is injective by irreducibility of the segment quotient.
