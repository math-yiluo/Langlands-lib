# Open-cell representatives modulo incoming maps

`cuspidalSpanning` proves [CuspidalSpanningStatement](CuspidalSpanning.md).
Fix the symmetric block shape $B$ of the word and put $P=P_B$.
For $I=i_B A$, the term at the cuts of $B$ is the space of smooth induced
sections with values in $r_B I$. We show that any linear map $L$ from this
term which kills each single-cut incoming map has the same value on a
given section as on some section whose values admit representatives
supported on the reversal orbit. The auxiliary result `spanning` only
uses quasicuspidality of $A$, positive total rank and symmetry of $B$.
It allows the target parabolic to be specified by a shape equal to $B$,
so the shape obtained by reconstructing from the cut set is covered.

## Induction on Jacquet support

For a Levi subrepresentation $U$ of $r_B I$, require the conclusion for
all sections taking values in $U$. At zero the only section is zero.
By [WholeStep.induction](CuspidalSteps.md) it suffices to pass from the
lower to the upper Jacquet image at a step indexed by a minimal permutation
$w$ which does not split source blocks. The condition that values belong to
one of these images is precisely `OrbitRegrouping.Values` for the Jacquet
projection and the corresponding corrected quotient support. Write $a$ for
the permutation matrix of $w$. The new orbit on $P\backslash G$ is the
right $P$-orbit of $Pa^{-1}$.

Apply [whole_ascent](WholeAscent.md). There are two cases.

* In the reversal case the inclusion of orbits gives equality by the
  double-coset criterion. This orbit is open by
  `isOpen_cosetOrbit_inverseReversal`, since the reversal permutation is
  self-inverse for a symmetric shape. Apply
  [split_open](OrbitProjection.md) to write the section as a section with
  open-cell representatives plus a section with lower values. Replace the
  second by induction. The sum has open-cell representatives by addition
  of representatives at each argument.
* Otherwise erase the indicated cut $i$ to get a shape $C$ with parabolic
  $Q\supseteq P$. The same $w$ is minimal for $(B,C)$ and the stabilizer of
  $Pa^{-1}$ in $Q$ lies in $P$. Enlarging the target block Weyl group
  shrinks the two-sided core, hence the upper support for $Q$ lies inside
  that for $P$. We can apply [reduce](OrbitProjection.md) using the two
  Jacquet projections. Equivariance follows from `Transition.inducing_mk`,
  and `Transition.quotient_mk` says that the transition projects a value
  represented by $y$ to the finer Jacquet class of the same $y$. Thus
  subtracting the transition of a suitable section from the coarser term
  leaves a section with lower values. Its image under $L$ is unchanged,
  so induction applies.

## Terminal quotient

The actual source $A$ is the tensor of the cuspidal representatives, hence
quasicuspidal by `glCuspidalTensor`. Take $L$ to be `GLComplex.termProjection`,
the insertion of the summand followed by the terminal projection. Since
the other summands of this degree are zero by hypothesis,
[projection_insertTerm_map_erase](IncomingCut.md) kills each of the incoming
maps separately. The general argument now gives precisely `OpenValues` and
the required equality of classes. The equal-rank hypothesis is unnecessary
once symmetry and the vanishing of the other summands are given.
