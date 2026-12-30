# Comparison with the aligned standard induction

This module concerns the comparison in Vogan, *Representations of Real
Reductive Lie Groups* (1981), Definition 6.6.11, Lemma 6.6.12, Definition
6.6.13 and Theorems 6.6.14–15 on pp. 418–421. Its argument uses the two
Lie image calculations, transport of derived values and the root gallery
of `VoganWallChange` to relate the two inducing procedures.

For the aligned minimal parabolic inside the θ-stable Levi, suppose the
θ-stable data are given. `alignedLineEquiv` identifies the compact-first
line restricted along the Cartan source (`alignedRestriction`) with the
mixed principal line by
their complex coordinates. `intertwines_principalLine` reduces covariance
to the compact group, split vectors and the two nilradicals. The first two
checks use `compactFirst_character` and `compactFirst_weight_split`.
Both nilradicals lie in the positive root sum by `mixedRadical_eq`, so
their Cartan projections vanish. Inverting the intertwiner and using the
compact degree identity proves `compactFirst_value` by transport.

For a cuspidal presentation with split exponent nonpositive on trace duals
of positive restricted roots, `change_polarization` first takes a derived
value to the split-first chamber. It passes along `derived_gallery` to the
compact-first chamber and then applies `compactFirst_value` for the
aligned data. The output module is unchanged.

Finally `cuspidalComparison_of_indecomposable` uses the presentation on
the full real parabolic. Uniqueness of the derived value identifies the
result with the total module of the covered family. The decomposition in
`VoganBottomExistence` and the assumed indecomposability of its pieces
then allow transport to the specified cuspidal summands. This last
implication leaves indecomposability as a hypothesis.
