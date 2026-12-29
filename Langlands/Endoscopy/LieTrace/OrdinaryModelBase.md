# Stable classes in prescribed coordinates

Let \(A\) be a pinned group over \(F\) split by \(K\), and identify
\(\Omega=F^{\mathrm{sep}}\) with \(K\) by \(\varphi\). A
`FullLevi.CoordinateModel` uses an integral pinning \(Q\) over \(\Omega\)
and a root datum equivalence \(L\) from a prescribed datum \(D\) to the
datum of \(A\). For a point \(X\) in the pinned Cartan of \(A\),
`coordinates` evaluates \(\chi\in D.X\) as
\(\varphi^{-1}(X(L\chi))\).

`ambientBase_mem` identifies the stable class of the rational base point
of a local family whenever these coordinates represent the family's
parameter. The result extends the chart calculation of
`FullLevi.y_mem_stableToralClass` to a change of root coordinates and
returns the class over the given splitting field.

* `lift_coordinates` uses the character differentials on the split torus
  to distinguish tangent vectors. Pulling back both the chart and its
  input along the same weight equivalence leaves the lift unchanged.
  `vec_coordinates` combines this with `SplittingFieldLift.vec_sep`.
* The representative property gives an element \(g\) conjugating the
  rational representative to the chart of \(Q\). The element \(m\) of
  the coordinate model conjugates the lifted torus of \(A\) to that of
  \(Q\). By `ConjugatesTori.adjoint_chartVector` and the weight identity
  of the model, \(m^{-1}g\) takes the representative to the chart of
  \(A\) over \(\Omega\).
* `mem_of_conjugate` applies \(\varphi\) to this last identity.
  Naturality of the adjoint action transports the conjugator, and the
  two inverse field maps cancel on the Lie vector. The full Levi
  inclusion is the identity, so this proves the claim for the ambient
  base point.

The proof produces membership directly, without a separate rational
point hypothesis on the stable toral class.
