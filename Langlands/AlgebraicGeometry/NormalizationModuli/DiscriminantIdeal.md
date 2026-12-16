# Discriminants on finite free charts

For a commutative ring homomorphism $f:R\to B$,
`Langlands.AlgebraicGeometry.NormalizationModuli.IsBasisDiscriminant f d`
means that $B$ admits a basis indexed by some $\mathrm{Fin}(n)$ over $R$
in which the determinant of the trace pairing equals $d$.
This gives a local equation for use with the discriminant denominator in
`NormalizationModuli.TraceBound`. The construction derives from Mathlib's
`Algebra.discr` and the following elementary properties.

* Any finite basis can be reindexed to yield such an equation. In particular
  every finite free algebra has one. For a nonzero ring, reindexing one basis
  by the index type of another reduces comparison to a square change of basis.
  `Algebra.discr_of_matrix_vecMul` gives the factor $\det(P)^2$, a unit for
  the change-of-basis matrix $P$. Thus `IsBasisDiscriminant.span_eq` gives
  equality of the generated ideals. The zero ring case is immediate.
* The discriminant in a scalar-extended basis is the image of the original
  discriminant. Indeed left multiplication by $1\otimes x$ is obtained from
  left multiplication by $x$ by scalar extension. Both linear trace on finite
  free modules and determinant commute with this operation. Transport through
  the canonical algebra equivalence gives `IsBasisDiscriminant.pushout` for
  any pushout of commutative rings.
* `IsBasisDiscriminant.isUnit` shows that an étale map with a basis
  discriminant has invertible discriminant. Over a separably closed field
  `Algebra.FormallyEtale.equivPiOfIsSepClosed` identifies the algebra with a
  product of copies of the field. The trace is the coordinate sum, so the
  trace matrix of the coordinate idempotents is the identity. Basis
  independence gives the unit ideal. In general, a maximal ideal containing
  the discriminant would give zero discriminant after base change to an
  algebraic closure of its residue field, a contradiction.
