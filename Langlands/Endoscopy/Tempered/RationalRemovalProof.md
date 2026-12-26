# From one generic image to the regular coefficient

`Langlands.Endoscopy.Tempered.rationalRemoval` proves
`RationalRemovalStatement`. The argument realizes the representation
step in the comparison of AGIKMS, Appendix D.2, pp. 181–182, and D.4,
pp. 188–189, for a dominant rational parabolic under the hypotheses
listed in the statement.

1. `splitting_dominant` takes the finite subset of simple roots pairing
   to zero with \(\zeta\). Dominance gives strict positivity on the
   complement. `standardCocharacter` identifies the parabolic, Levi
   and radical of the resulting standard datum with those of \(\zeta\).
   These equalities identify the parabolic records, so `inductionSplitting`
   supplies smoothness after inflation, admissibility of normalized
   induction and a finite irreducible splitting.
2. `pinnedHeredity` gives Bruhat cells for the phase of the simple
   coordinates and its restriction to the Levi. In `removal_of_one_copy`,
   `bruhatHeredity` identifies the two spaces of Whittaker functionals
   for every retained index. Apply `genericCopy` to the assumed
   embedding to see that its induction has a nonzero functional. Its
   Levi index is therefore generic. Levi uniqueness identifies every
   generic index with this retained one, proving the required invariance
   under the lift. The dimension of the induced Whittaker space at
   that index is one by the same identification.
3. For an arbitrary splitting, `generic_actions` first shows that
   a generic summand has nonzero inclusion by composing with its
   retraction. By `genericCopy` the ambient member has a nonzero
   functional and hence is the distinguished member. A second
   application of `genericCopy` puts the summand inside the original
   image by dimension one. The action on the image fixes this summand
   pointwise.
4. Use `genericCoefficient` for one chosen family of splittings to
   obtain a nonzero group test with operator sum one. For any family
   of splittings the previous steps give the hypotheses on the source
   of `connectedRemoval`. With the regular test, the target generic
   pairing conditions and proportionality, that result gives \(e=1\)
   and equality of distributions on matching pairs.
