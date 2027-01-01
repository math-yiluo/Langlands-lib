# The regular operator for the diagonal inversion product

`LinearDirections.EntryValue` specifies an operator by a target entry
volume and a scalar function of the split parameter. It requires
integral data with exactly that measure and scalar. For **every** set
of data matching them, the regular value at the specified parameter
exists and equals this operator uniquely. Here `IntegralData.Matches`
allows a positive change of scale in the measure compensated in the
multiplier on a nonempty open set. `EntryValue.exists_integral` gives
the regular value for the exact data by taking the trivial match.

`entryValue_of_inversions` starts with `PositionedComparison`, an
irreducible unitary zero Levi representation, nonzero scale and
transport of the entry coordinates. Suppose all detected spectra give
the stated scalar as their inversion multiplier. Choose positions and
a Haar measure to obtain a detected spectrum. Its real trace gives
integral data via `RealTrace.entryData`, with the exact multiplier by
`entryMultiplier_eq`. Apply `inversion_value_iff` for all matches.

The specializations `glReal_entryValue` and `glComplex_entryValue`
apply to a complete GL flag, an irreducible unitary representation of
the full diagonal Levi, and a permutation with an ordinary or twisted
return as in `FlagPair.Returns`. The supplied character data have
exponent zero and describe the action on the zero Levi. For a real
additive parameter \(a\ne 0\), the scalar is the product of pinned
quotient blocks over inversions from `ArchimedeanEntryProduct`. The
measure is the target frame volume with scale \(\sqrt{|a|}\) on a real
coordinate over \(\mathbb R\) and \(\sqrt{2|a|}\) on each real and
imaginary coordinate over \(\mathbb C\). The complex character uses
the trace convention.

At `phaseParameter` there is a unique operator satisfying both
`EntryValue` and `UpperComparison`. In particular, the entire source
and target Jacquet families of `UpperComparison` on the same upper
cell obey the Whittaker equation for this regular value. The proof
uses the upper comparison for existence and uniqueness, the split
action for irreducibility on the zero Levi, and transport by the
signed permutation lift for the frame condition. No spectrum occurs
in the explicit measure or scalar.

This derives the integral description in the complete linear case
from the normalization in AGIKMS v3 §1.7, pp. 24–25, and the comparison
of Theorem 1.8.1, p. 27. Regularity concerns the normalized family and
does not require separate regularity of all its factors.
