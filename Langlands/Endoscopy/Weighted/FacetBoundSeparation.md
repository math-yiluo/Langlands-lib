# Recovering root coordinates inside a Lie filtration

`SubsystemMotion.Compatible` records three closure properties of a family
of bounds \(H_d\) on a geometric Lie algebra and its restriction to the
toral subspace. At each depth the family is closed under addition and
scaling by integral elements. Brackets add depths, and toral membership is
given by the valuation bounds on all characters.

The key step in `Compatible.root_projection` is separation by coroots.
For distinct roots \(a,b\), `separating_coroot` finds a coroot \(j^\vee\)
such that \(\langle a-b,j^\vee\rangle\) is a unit. For opposite roots the
difference is, up to sign, \(4\), and \(2\) is a unit. Otherwise the roots
are linearly independent by reducedness, so the rank and prime hypotheses
give residue characteristic at least \(5\). The list of pairs of Cartan
integers in
`RootPairing.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed'` shows
that at least one off-diagonal integer lies in \([-1,1]\). The corresponding
coroot gives a difference of absolute value between \(1\) and \(3\).

Write \(A_j\) for the bracket with the coroot tangent of \(j\). This
preserves \(H_d\), since the tangent belongs to \(H_0\).
Applying \(A_a\) first kills the toral component and multiplies the
\(a\)-coordinate by \(2\). For each other root \(b\) the operator
\[
 \frac{A_j-\langle b,j^\vee\rangle\,\mathrm{id}}
      {\langle a-b,j^\vee\rangle}
\]
preserves \(H_d\), leaves the \(a\)-coordinate unchanged, and kills
the \(b\)-coordinate without introducing any new nonzero coordinate.
`erase_coordinates` performs this construction by induction on a finite
set. Dividing by \(2\) recovers the desired root component. Subtracting
all the root components recovers the toral part.

Thus, if each root line has threshold \(d-q(a)\) for its scalar valuation,
`Compatible.rootBound_iff` identifies \(H_d\) with `rootBound C q d`.
The unit brackets from `FacetBoundBracket` imply
\(q(a)+q(-a)\leq 0\) and \(q(a)+q(b)\leq q(a+b)\) whenever the indicated
roots occur. In the opposite case this uses the exact depth of the
coroot tangent.
