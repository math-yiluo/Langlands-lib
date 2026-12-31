# Mixed transfer at corresponding central translates

`Mixed.Conorms` is a hypothesis on a **fixed** pair \(f,g\) in the setting
of `OrbitalAverage`. For every admissible triple, linked point and choice
of target orbital data, a single regular mass \(b\) and calibrated singular
families \(p,c\) must give both orbital decompositions simultaneously
at every positive twisted central translate \(\ell\). The arguments are
`translate ℓ f` and `shift B D (m.n ℓ) g`. The formal finite sums
\(P(\ell),Q(\ell)\) may vary with \(\ell\). The real Jordan measures,
central tuples, character parameters, scales and Haar choices are fixed.
The real torus measures enter as supplied measures. The selected real
and finite places have nonsquare radicand.

The source expression uses `Mixed.orbitalExpansion`, with actual finite
transfers in both the regular and singular terms. The target expression
uses `Mixed.expansion`. `iff_torusConorms` gives the equivalent
ambient-coordinate decompositions by pushing the finite sums through
`ambientSource` and `ambientTarget`. This uses the two expansion
identities of `MixedProductExpansion`.

If the target family is the termwise transfer of the source sums,
`matchesTranslates_transfer` applies `orbitalExpansion_eq_transfer`
directly. For independent target sums, assume a nonempty family of
real places, global nonsquareness, an open window and regular agreement
at every translate. `iff_transfer` then replaces the target sums by
the termwise transfers inside the decompositions. Indeed, interpolation
determines the full target expansion from regular rows, including the
singular part. This proves `matchesTranslates` for the original pair.

`conormSums` exhibits the common interpolated functional explicitly.
Consequently `matchesTranslates_of_move` also works from agreement
at the identity if the two regular sums move by a common rule and a
relative character of bounded exponent. For a connected reductive
group, existence of roots in the positive twisted centre makes that
character trivial, by `ConormSums.matchesTranslates_of_exponent`.

`averagedMatching` applies `OrbitalAverage.averaged` with its inputs,
quasi-semisimplicity, split regularity, elliptic measures and test
hypotheses. This retains the measure ratio in `m.AveragedMatching`.
The results require the stated orbital decompositions and do not
construct them for arbitrary global tests.
