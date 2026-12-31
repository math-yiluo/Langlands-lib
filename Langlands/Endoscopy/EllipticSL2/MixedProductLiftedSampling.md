# Choosing lifted presentations separately for finite subfamilies

Consider fixed families of global tests `f,g` and corresponding positive
central translates. The mixed sums `P,Q` on the source and genuine target
are indexed by a member and a translate. The auxiliary target is always
`compared hρ Q`. All choices of lifts project to the specified regular
samples and central tuples. Use the same real and finite places, window,
normalizations and central labelling `z,π` throughout.

`Mixed.Lifts.Bounded` requires expansions for the translated orbitals
on a specified finite set of indices, with independent coefficients on
the two sides for each linked pair and orbital datum. The bounds `U,V`
on the combined trace supports apply after the regular lift weights and
the singular target weights have been absorbed. The results use global
half-traces for the regular part and tuples of finite traces for the
singular part. Given `RealFormula`, `bounded_iff` proves equivalence to
`Mixed.BoundedOn` for the descended target family. In one direction
rewrite by `sourceExpansion_eq` and `targetExpansion_eq`. In the other
direction undo the weights by `scaleRegularMass_inv` and
`centralMass_surjective`.

`EitherBounded` allows either the genuine or auxiliary orbital sums on
the chosen finite set. Assume nonsquare parameters globally and at all
selected places, at least one real place, an open window, real group Haar
measures and regular quotient measures compatible with the given group
and torus measures. Each `u i` is a non-norm. The auxiliary characters
`ρ` are smooth, `χ` restricts to the norm sign on scalars, and
`rootParameter (χ i) x * θ i (hilbertMap _ x) = 1` for each `i,x`.
`EitherBounded.down` uses `genuineFormula`, `auxiliaryFormula` and
`down_compared` to obtain the same ordinary expansion condition.

Write \(D_0=|U|+|J|\,2^{|I|}\,|V|\). Assume `EitherBounded` on **every**
subfamily of size at most \(D_0+1\) and lifted regular agreement at each
index. The presentation, lifts and compatible finite orbit quotients can
vary between these subfamilies and independently between the regular
comparisons. `matchesTranslates_iff_selected` proves matching of all
corresponding translates exactly when the comparisons at all rational
conorms hold on a list satisfying `Samples`. By `Mixed.exists_references`
such a list of length at most \(D_0\) exists. The proof descends regular
agreement by `liftedAgreement_iff`, combines the bounded expansions by
`boundedConorms_iff_finite`, and applies `Samples.matchesTranslates_iff`.

With the geometric inputs to `OrbitalAverage.averaged`, elliptic measures,
twist hypotheses and test conditions, `averagedMatching_of_selected`
gives the averaged comparisons for the same original tests. The finite
list concerns comparisons at conorms. The regular agreements and bounded
subfamily hypotheses retain their full quantifiers.
