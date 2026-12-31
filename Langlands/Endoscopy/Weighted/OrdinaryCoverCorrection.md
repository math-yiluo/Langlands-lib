# A pinned diagonalizer lifted to the simply connected cover

Fix a local Lie family \(U\), a regular parameter \(b\) and a toral
representative \(Z\). For a choice \(a\) of the data for the algebraic
fundamental group, `LocalLieFamily.CoverCorrection` records a point of
the simply connected cover whose projection \(g\) diagonalizes \(U.y(b)\)
at \(Z\). It also gives a regular Cartan point \(z\) with coordinates
given by \(Z\), and Weyl elements \(w_\sigma\). The Galois action on the
root values of \(z\) is the pinned action followed by \(w_\sigma\).
For every reduced word for \(w_\sigma\), the corresponding corrected
representative projects under the base change identification to
\(g\,\sigma(g)^{-1}\).

`LocalLieFamily.coverCorrection` proves existence in characteristic zero
when the orbit of \(Z\) is \(b\). It refines the diagonalization and
correction argument of `LocalLieFamily.pinned_correction`.

* `unipotent_mem_cover` first handles an arbitrary dynamic unipotent
  point over an algebraically closed field. Such a point belongs to
  the derived subgroup by `Dynamic.unipotent_le_derivedSubgroup`.
  Formation of the derived inclusion commutes with field extension.
  After identifying the resulting points by base change, surjectivity
  and local finite presentation of the central isogeny give the lift.
* The normalized transporter from `PinnedTransition.exists_cellLift`
  is a product of two such points for opposite cocharacters. Its
  inverse therefore lifts over the separable closure, which is
  algebraically closed in characteristic zero.
* Galois translation preserves normalization. Equality of invariants
  gives the Weyl elements and the coordinate formulas give the
  permutation of root values. Finally `correction_of_cellLift` identifies
  the transition to each translated transporter with the correction for
  every reduced word. All these identities use the projection of the
  chosen lift.
