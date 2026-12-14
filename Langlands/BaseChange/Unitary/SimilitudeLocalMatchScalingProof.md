# Rescaling matched orbital measures

`Langlands.BaseChange.Unitary.similitudeLocalMatchScaling` proves `SimilitudeLocalMatchScaling`.

For an arbitrary topological group with the supplied measures, `change_orbital_measures` multiplies each centralizer measure by $c>0$ and its quotient measure by $c^{-1}$. Positivity preserves the Haar and nonvanishing conditions. Right translation invariance and regularity persist under scaling. On quotient representatives the average over the centralizer is multiplied by $c$. The scaled average is integrable for continuous compactly supported input, and the outer integral contributes the reciprocal factor. This proves the quotient formula for the original ambient Haar measure. The scaling identity for total Bochner integrals also gives the orbital value at any test function.

The proof applies this construction twice. In both transport conditions pushforward by the continuous centralizer isomorphism commutes with the common scalar. The original representatives still work, since the reciprocal scalar distributes through each finite sum and preserves each equality required at a stabilizing place.
