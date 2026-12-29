# Normalized split exponents at the two chambers

Vogan, *Representations of Real Reductive Lie Groups* (1981), Definition
4.1.3 on p. 138 and Theorem 6.6.15 on pp. 420–421, provides the context
of normalized induction and comparison of the two constructions. The
formulas here follow from `ParabolicCartanRho`, `VoganWallTrace` and
`VoganChamberHalfSums` in the Library's convention for the action on the
inducing line.

Suppose an injective complex Lie map sends the complexified nilradical
of a real parabolic pair onto the sum of a finite set of Cartan root
spaces. If a split direction maps into the complex Cartan, evaluation of
the half-sum there equals the real parabolic half-trace on the original
direction. In `positiveRho_map_nilradical` the split subalgebra itself
supplies the split-space equality for `trace_splitAdComplex_restrict_range`.
Transport by the Lie map preserves the bracket and conjugates the action
on the complexified nilradical into the one in `trace_rootSum`. Comparing
the traces gives the equality after cancellation of two.

When the split part is that of the Cartan of a character datum, apply
this identity first to the ambient group with the identity embedding,
then to the aligned parabolic in the θ-stable Levi with its inclusion.
The second image consists of the positive split roots of compact degree
zero by intersection with the Levi weights. The cancellations in
`VoganChamberHalfSums` allow each evaluation to use its corresponding
full chamber. For a split exponent ν of the datum, `splitFirst_weight_split`
and `compactFirst_weight_split` therefore give ν plus the ρ of the real
parabolic in the respective group. The split part is common to both pairs.
