# The cocharacter lattice in a relative fixed space

Write \(F_M\) for the monodromy-fixed Levi flat in a finite-dimensional
real apartment \(V\) with invariant frame \(e\), and \(a_M\) for the same
flat viewed inside \(F_\varnothing\). For \(M\subseteq N\), the map
`InvariantCut.truncationProjection` first projects to \(F_M\), then
projects inside the fixed ambient space to
\[
    E = a_M\cap a_N^\perp .
\]
On the geometric cocharacter lattice \(Y\) this is precisely the
composition `HeightBlock.faceVector (heightVector e σ M) (inside e σ N)`
used to translate the base chamber. `faceVector_hasLatticeBasis` proves
that its image is the integer span of a real basis of \(E\).

## Extending the integer functionals

The argument derives this from the integral root datum and the criterion
`HasLatticeBasis.of_range`. The vectors of \(Y\) span \(V\) over the
reals by scalar extension first to the rationals and then to the reals.
The projection is surjective since it fixes every element of \(E\).

Take an integer functional on \(Y\) vanishing on the kernel of the
projection on \(Y\). By the perfect pairing it is given by a character
\(x\). To see that its real evaluation factors through the projection,
consider the two components discarded by the projection.

* The component discarded on passing to \(F_M\) belongs to \(F_M^\perp\).
  By `InvariantFrame.relation_space` this is spanned by integral
  cocharacters from the centre relations. All project to zero, so the
  evaluation vanishes on this component.
* Since \(a_N\subseteq a_M\), projection of \(w\in a_M\) onto \(E\)
  subtracts its projection onto \(a_N\). This follows by checking
  membership and orthogonality. The character vanishes on the integral
  vectors of \(F_N\), since these too project to zero.

For the second component `InvariantFrame.eval_zero_fixed` passes from
integral tests to an arbitrary \(v\in F_N\). Evaluate the whole character
lattice at \(v\). Its image in \(\mathbb R\) is a finitely generated
torsion-free abelian group. Every integer functional on this image,
pulled back to the character lattice, is a cocharacter whose vector lies
in \(F_N\). Indeed it preserves all the vanishing and monodromy equations
for evaluation at \(v\). The integral tests therefore give zero on the
value of \(x\) under every such functional. The integer dual separates
points of the free image, so \(x\) evaluates to zero at \(v\).

Thus evaluation on \(E\) extends the desired functional. The criterion
gives a lattice basis and hence the discreteness, countability and
fundamental domain conclusions of `IntegralDualLattice`.
