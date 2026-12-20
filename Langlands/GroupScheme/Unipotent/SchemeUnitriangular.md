# The unitriangular representation of an affine group scheme

Let $U$ be an affine group scheme over a field $F$ (`IsAffineHom U.X.hom`) with coordinate
Hopf algebra $A$ = `AffineCoordinates.hopfAlgebra U`, and let
`K : UnitriangularCoefficients F A n` be a unitriangular matrix $M$ of Hopf coefficients
generating $A$ (see `HopfUnitriangular`). This module connects the scheme $U$ with the matrix
equations `K.equations`.

## Points and matrices

`affinePointHom U S x` is the $F$-algebra map $A\to S$ attached to an $S$-valued point $x$ of
$U$; every algebra map arises this way (`affinePointHom_algPoint`), and a homomorphism
$f:U\to H$ acts through its pullback on coordinates (`affinePointHom_comp`).

`K.rep` is the matrix representation $U\to\mathrm{GL}_n$ given by $M$
(`AffineLinearEmbedding.toGLHom` of the corepresentation of $U$). It is a closed immersion
(`isClosedSubgroup_rep`, from `AffineLinearEmbedding.isClosedSubgroup_toGLHom`, because the
entries of $M$ generate $A$), hence a monomorphism (`mono_rep`). The matrix of an $S$-point
$x$ is $M$ evaluated by the algebra map of $x$ (`affineMatrix_rep`). Therefore:

* `affineMatrix_rep_injective`: distinct points have distinct matrices;
* `affineMatrix_rep_mem_points`: matrices of points solve the equations;
* `exists_affineMatrix_rep_eq`: every solution over $S$ is the matrix of a point, since by
  `mem_points_iff` it is $M$ evaluated by an algebra map.

## The Lie algebra

The Lie algebra of $U$ is `lieKernel U F`, the dual-number points reducing to $1$. The matrix
of such a point is $1+\varepsilon T$ with $T$ its tangent matrix (`affineMatrix_rep_lieKernel`,
using `affineMatrix_rep_reduction`), so the differential `K.rep.kernelDifferential F` lands in
the tangent space $\mathfrak u$ = `K.equations.lie` by `mem_lie_iff`
(`kernelDifferential_rep_mem_lie`). Conversely a tangent vector $Y$ gives the dual-number
solution $1+\varepsilon Y$, which is the matrix of a dual-number point, and that point reduces
to $1$ because its reduction has matrix $1$ (`exists_kernelDifferential_rep_eq`). The
differential is injective since `K.rep` is a monomorphism (`kernelDifferential_rep_injective`).
So `lieEquiv` is a linear equivalence from the Lie algebra of $U$ onto $\mathfrak u$, given
by the differential (`coe_lieEquiv`).

## Endomorphisms

An endomorphism $a$ of $U$ pulls back to a bialgebra endomorphism of $A$, and `K.endo a` is the
induced polynomial endomorphism of the equations (`polyEndo`). It computes the action of $a$
on matrices of points (`affineMatrix_rep_comp`), and its differential computes the action of
$a$ on the Lie algebra: $d\rho(\mathrm{Lie}(a)X)=d(\texttt{K.endo}\ a)(d\rho X)$
(`kernelDifferential_rep_targetMapLinear`, comparing the $\varepsilon$-parts of the matrix of
$a(X)$ computed in both ways).

## Rational points

For a topological ring structure on $F$, `rationalMatrix_rep` identifies the rational matrix
of a rational point with the matrix of the corresponding $F$-valued point
(`rationalPointsAffineHomeomorph`). Consequently the rational matrices are injective
(`rationalMatrix_rep_injective`), are exactly the solutions over $F$
(`rationalMatrix_rep_mem_points`, `exists_rationalMatrix_rep_eq`), and an endomorphism acts on
them by its polynomial endomorphism (`rationalMatrix_rep_map`).
