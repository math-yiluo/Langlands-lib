# Diagonal parabolic pairs for the classical matrix groups

`ClassicalForm.FlagPair R lab` is a `ParabolicPair` whose regular element
is the diagonal matrix with real entries \(-\mathrm{lab}(i)\). Thus the
commutator with this element acts on the \((i,j)\)-entry by the difference
\(\mathrm{lab}(j)-\mathrm{lab}(i)\). Labels can be in any order. This
construction uses the block conventions of AGIKMS §§1.1–1.3 and the
integer labels of `SelfDualBlocks` and `SplitBC`.

`FormLie.flag` applies the diagonal grading construction to integer labels
with opposite signs on paired coordinates, then uses `Grading.pair` to
supply the whole split part. The form equations are specialized as follows.

* `bcLie` uses the signed reversal Gram matrix on `SplitBC.points`. The
  determinant restriction for odd special orthogonal groups leaves the
  Lie algebra unchanged by `IsometryModel.realize_lie`. `bcFlag` allows
  any self-dual labels and `bcStandard` uses labels from the cuts.
* `unitaryLie` uses complex conjugation. The signed antidiagonal in column
  \(j\) has sign \((-1)^{\operatorname{rev}(j)}\), as shown entrywise
  by `signedAnti_monomial`. `unitaryFlag` and `unitaryStandard` give
  pairs in either dimension parity.
* `orthogonalLie` and `specialLie` use the same Gram permutation. The
  special group inclusion gives equality of the Lie algebras. In split
  coordinates the permutation reverses every index. In nonsplit coordinates
  the middle two axes are fixed and all remaining indices are reversed.
  This gives `evenPerm_invol` by cases. `orthogonalFlag` and `specialFlag`
  apply to any compatible labeling. `evenPerm_widen` covers flags leaving
  the middle plane uncut in both models. `evenPerm_split` also allows a
  cut through the split plane.

For the full general linear group `linearFlag` uses the matrix exponential
unit at each time to witness Lie membership. Conjugate transpose fixes
the real diagonal. `glRealFlag` and `glComplexFlag` therefore allow
arbitrary integer labels, including in the first-coordinate descriptions
of split unitary groups.
