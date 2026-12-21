# Common refinement by absolute root lines

`classicalPinned` proves `ClassicalPinnedStatement`. The two ways to group
the pinned action come from AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, proof of
Lemma A.6.1, pp. 154–156 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Under the given `RootBasis` and path hypotheses the proof compares the
two groupings in the exact Grothendieck group, before taking determinants.

`classicalPinned` marks one member of each moving pair using a well-order
of the lattice. It marks a fixed coroot precisely in odd unitary type.
Each marked index receives the class of $\eta$, each unmarked one the
class of the trivial line. The marking on an exchanged pair labels the
two eigenvectors obtained by diagonalizing the pair. The individual
absolute lines in that pair need not be invariant.

In a row the action on indices is involutive because its underlying map
is one of the three diagram actions. The marking and coefficient conditions
give `SignedOrbit.Monomial`. The theorem `signedOrbitClass` identifies the
sum in this row with the exact class of the given representation.

In a column `classicalOrbitFibre` identifies the entire fibre. The sum
on an exchanged pair is independent of the choice of well-order. A fixed
singleton contributes the trivial character and the additional fixed line
of a triple contributes $\eta$. Thus `Shape.pinned` gives $[1]$,
$[1]+[\eta]$ and $[1]+2[\eta]$ for the singleton, pair and triple,
respectively. The lemma `ClassicalPinned.shape_neg` uses disjointness of
the positive and negative label sets to show that either sign gives the
same shape.

Write $D$ for the absolute returning coroots and $C_\alpha$ for the class
assigned to $\alpha$. The common pieces are
$$
  \mathrm{piece}(\beta,z)=
  \sum_{\substack{\alpha\in D\\
           \operatorname{restrict}_L(\alpha)=\beta\\
           \operatorname{fold}_L(\alpha)=z}} C_\alpha .
$$
The image and full-fibre identities in the two
path realizations permit summation by the second index for a row and by
the first for a column. Commuting the two filters identifies the pieces.
