# Refining a parabolic pair inside its zero Levi

For a parabolic pair \(P\) of \(G\) and a parabolic pair \(Q\) of \(M_P\), the
split component of the refinement is \(\mathfrak a_Q\oplus\mathfrak a_P\).
The positive weights of this split component are ordered first by their
values on the regular element of \(P\), then by their values on the regular
element of \(Q\). This is the split Lie algebra construction for induction
in stages in Knapp, *Representation Theory of Semisimple Groups* (1986),
Chapter VII, §2, equation (7.5).

`ParabolicPair.refinement` constructs this pair. The summands commute because
\(\mathfrak a_Q\) lies in the zero Levi Lie algebra of \(P\), which also makes
the sum direct. To check the split center, subtract the orthogonal projection
to \(\mathfrak a_P\) from a fixed element in the center of the joint
centralizer. The remainder is in the zero Levi Lie algebra of \(P\), where
the split center condition for \(Q\) puts it in \(\mathfrak a_Q\).

The regular element is a sufficiently small positive perturbation of the
regular element of \(P\) in the direction of the regular element of \(Q\).
Finiteness of the nonzero restricted weight spaces gives one perturbation
for all weights. The weights vanishing at the perturbation vanish at both
regular elements. Regularity of \(P\) and regularity of \(Q\) after
subtracting the split projection then give the joint centralizer condition.

`ParabolicPair.refinementSplitEquiv` is addition on the two summands.
`ParabolicPair.pos_regularElement_refinement_iff` records the resulting
positivity criterion.
