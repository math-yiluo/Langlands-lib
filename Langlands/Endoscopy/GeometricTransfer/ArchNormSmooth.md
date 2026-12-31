# Smooth target parameters for the geometric norm

For the geometric correspondence in Mœglin–Waldspurger, vol. 1, I.1.8
and I.5.7, the parameter `targetValue` of `ArchNormMap` uses geometric
representations even at rational points. This module verifies its regularity
and invariance for use in localization as in I.5.2. The base is an `RCLike`
field. We use a geometric norm datum `N`, a complex embedding of the
algebraic closure continuous on the base, twisted trace coordinates `A`
and any matrix representation $\sigma$ of the geometric target. The
representation need not be faithful for these assertions.

* `targetValue_geometric` follows by extending the two points to the
  algebraic closure and using twisted conjugacy invariance there.
* For an affine target, `continuous_targetValue` and `smooth_targetValue`
  treat respectively the function itself and its pullback by a continuous
  homomorphism from the rational points of an affine group locally of finite
  type equipped with real Lie group charts. The twisted trace coordinates
  use `ArchTwistedTrace`. The matrix representation on rational points
  is continuous by the same argument, applied with zero intertwiner. Its
  pullback is smooth by automatic smoothness for homomorphisms into the
  units of a finite-dimensional algebra. Writing $M$ for the matrix of
  the pullback and $B$ for the constant matrix of $(e')^{-1}$, we take
  characteristic coefficients of $M(x)B$ and $B^{-1}M(x^{-1})$.
  These coefficients are polynomial in the entries of their arguments.
* For a connected reductive target, `targetValue_jordan` proves constancy
  on points with a given semisimple part. After extension and translation
  by $(e')^{-1}$, a unipotent element in the twisted centralizer gives a
  unipotent matrix $U$ commuting with the translated matrix $S$. The
  perturbation $US-S=(U-1)S$ is nilpotent and commutes with $S$. Thus the
  characteristic polynomial is unchanged by `CentralChart.charpoly_add`.
  Applying this once more to $(US)^{-1}$ gives the claim for the inverse,
  since $U(US)^{-1}=S^{-1}$. The twisted traces already have this Jordan
  property.
