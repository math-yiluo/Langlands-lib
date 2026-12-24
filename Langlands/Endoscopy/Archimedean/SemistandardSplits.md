# Finitely many semistandard split components

Fix a minimal parabolic pair $P_0$ in a linear real reductive group.
Write $L_P$ for the full Levi subgroup and $\mathfrak a_P$ for the split
part of a pair $P$. Then

$$
L_{P_0}\subseteq L_P \quad\Longleftrightarrow\quad
\mathfrak a_P\subseteq\mathfrak a_{P_0}.
$$

`SemistandardSplitsStatement` also asserts that the sets of split parts and
of full Levi subgroups satisfying these inclusions are finite. The regular
element specifying the positive chamber within a parabolic pair can vary
continuously, so finiteness here concerns the two indicated projections.

This is a derived ingredient for the support bound in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
IV.3.4 (1), p. 461. The semistandard condition in `NormalizerLift.IsElliptic`
uses the inclusion of the minimal Levi. Its Lie algebra centralizes the
smaller split space. Minimality and the common-kernel description in
`ParabolicPair.chamberPointRootKernel` reduce the possible split spaces to
subsets of a finite restricted root set. Their centralizers are the
corresponding Levi subgroups.
