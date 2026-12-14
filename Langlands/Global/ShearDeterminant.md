# The ideal of shear determinants

Let $M$ be a finite free module over a commutative rational algebra $R$.
For endomorphisms $X,Y,Z,T$ of $M$, `shearDet` is the function

$$D(r,s)=\det(Y+rX-\tfrac12 r^2 Z+sTZ).$$

The quadratic term comes from completing the square in the hyperbolic plane
of `framePivot`. These are internal algebraic lemmas for passing from the
field argument in `CommutingPencil` to parameters over the finite adeles.

* `shearDet_map_congr` says that after applying any commutative ring map
  out of $R$, the value depends only on the images of $r,s$. Indeed,
  determinants commute with base change, and the scalars on the extended
  module act through the ring map.
* `exists_shearDet_combination` assumes that $T$ is invertible and commutes
  with $X,Y,Z$, and that $\det X,\det Y$ are coprime. It gives a finite
  linear combination over $R$ of values $D(r,s)$ at **rational** parameter
  pairs equal to one. In any residue field at a maximal ideal, coprimality
  makes at least one of $X,Y$ invertible after base change. The rational
  numbers still inject into that field. Thus `exists_unit_shear` gives a
  rational parameter pair whose determinant survives reduction. No maximal
  ideal contains all the values, so their span contains one. Expanding span
  membership yields the claimed finite sum.
