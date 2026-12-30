# Finite profiles of stable entries

`UnramifiedLeviSystem.profile` records the inputs to the stable recursion down to a given depth. At depth zero it discards all information. At positive depth it returns `none` unless the group is both quasisplit and unramified. For an active entry it records the ordinary transferred value together with the multiset of pairs consisting of a branch coefficient and the profile of the child one level down. Multiplicities matter even for coincident coefficients and child profiles.

For entries $a,b$, `matches_iff_profile` identifies membership in `Matching.largest` with equality of their profiles at depth $1+\dim(a)$, where the dimension is the system's decreasing parameter. `stable_of_profile` consequently gives equality of the two stable values. Equality of the stable values alone need not determine the branch data.

## Why this depth suffices

`Matching.profile_eq` uses the branch bijection at each active pair, then induction on the depth, to prove equality at every depth for any matching. Conversely, `byProfile` relates entries when some depth strictly greater than the first dimension gives equal profiles. This depth is positive, so the outer option detects activity on both sides. For active entries equality identifies the transferred values and gives a bijection between the finite branch sets. Indeed, `match_multiset` uses the multiplicity of each pair to equate the cardinalities of the two fibres and combines equivalences of these fibres. Each matched pair has equal coefficients and equal profiles at the preceding depth. Strict dimension decrease on the first side makes that depth sufficient again. This constructs a matching with no dimension comparison between the two sides.

The profile is a derived criterion for the recursion of Arthur, *A stable trace formula I*, §8, (8.1)–(8.2), pp. 104–106. It supplies a way to compare entries under changes of extension representatives as in the proof of Lemma 9.2, (9.14), pp. 91–94 of *On the transfer of distributions: weighted orbital integrals*. The criterion uses equality of finite data with complex labels. It does not assert effective decidability of transfer identities.
