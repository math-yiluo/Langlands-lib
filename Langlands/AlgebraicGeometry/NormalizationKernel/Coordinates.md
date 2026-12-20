# The quotient of finite algebra units as an affine group

For $i:A\hookrightarrow B$ an inclusion of finite dimensional commutative
algebras over an algebraically closed field $k$, `cosetFunctor` sends $R$
to the quotient of $(R\otimes_k B)^\times$ by the image of
$(R\otimes_k A)^\times$. The construction below represents the functor
needed for a finite conductor square.

Given a `Slice` with projection $p$, `vector` uses a basis of $\ker p$
to parametrize the affine space $1+\ker p$. `vector_repr` recovers its
coordinates by applying $1-ip$ and taking basis coefficients.
`vector_surjective` proves that every vector with projection one arises
this way after scalar extension. Localize the polynomial algebra at the
norm of the generic vector. This imposes precisely the unit condition
by the determinant criterion for multiplication. The polynomial is
nonzero since the vector one gives a point of the open.

`point_bijective` sends each such point to its coset. Every coset has a
representative on the slice by `Slice.solution`. If two representatives
on the slice differ by multiplication by a unit of the subalgebra,
uniqueness in the same lemma identifies that multiplier with one. The
coordinate bijection commutes with every coefficient map. Applying
`GroupScheme.Corepresented.commGroupScheme` gives the group and its
multiplication. The relative spectrum adjunction gives `points` and
`points_natural` on arbitrary test schemes, with the algebra of global
sections as coefficient ring.

The scheme is affine of finite type by the localization presentation.
`dim` applies `SchemeFiberGeometry.ringKrullDim_away_eq_of_finiteType_domain`
to identify its dimension with the number of variables. This is the
dimension of $\ker p$, equal to $\dim B-\dim A$ by `dimension_add`.
