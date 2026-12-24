# Absolute comparison on the common refined classes

This is the coefficient comparison in Waldspurger §5.4, equations (5)–(6),
expressed on the representatives of `CommonRefinement`. It combines
`LeviSourceFactor` and the normalization argument of `LeviNormalizedIntegral`.

`Factors` starts with a matched expansion for each surviving twist. Its
transport identifies the geometric Lie orbits and their characters with
those of a single pinned chart. The point compatibility is an equality
in the geometric Lie algebra, before passage to orbits. These are input
conditions on the expansions.

`source` applies `MatchedExpansion.compare_source` at `J.point ⟨x,a⟩`.
This is definitionally the projection of the representative obtained by
inverse conjugation by the transporter. `compare` uses the character
restriction to evaluate the transporter in the ambient group. It applies
`moved_sourceFactor` to a descent family with empty face set, since only
the original class, twist and character enter that formula. The result is

\[
  \omega(g_{i,x})\Delta_{i,x}\,\omega(a)
    = \kappa(i)\,\Delta_{\mathrm{Lie}}(J.\mathrm{point}(x,a)).
\]

Here the group coefficient on the left is the one in the initial sum,
with the first character accounting for the move to the new representative.
The scalar is computed from the base of the matched expansion. No face,
class or refining transporter is an argument of this scalar.

`AbsoluteData` supplies matching roots, common pinning generators and a
realization with the same bundle as an unramified reference. Comparing the
base factors and evaluating the reference multiplier gives the quotient
of the source and target extension lifts. Thus `one_iff` characterizes
normalization by equality of those lifts. Membership in the two unit
cosets suffices by `equalLifts_of_mem`. With equal lifts, `normalized`
identifies the coefficient with the pinned Lie factor itself.
