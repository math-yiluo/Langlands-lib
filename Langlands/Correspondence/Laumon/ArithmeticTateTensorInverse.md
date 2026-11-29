# Tensor inverses of arithmetic Tate twists

Let \(X\) be a scheme over a field \(k\), and let \(\ell\) be a prime distinct
from the characteristic of \(k\). The coefficient ring is the condensed
\(\overline{\mathbf Q}_\ell\) on the pro-étale site of \(X\).
`AlgebraicGeometry.ProEtale.isInvertible_tateTwistNat` proves that each
nonnegative Tate sheaf is tensor-invertible. For \(d\geq 0\),
`AlgebraicGeometry.ProEtale.tateTwistTensorNegIso` is evaluation
\[
  \overline{\mathbf Q}_\ell(d+1)\otimes
  \overline{\mathbf Q}_\ell(-d-1) \xrightarrow{\ \sim\ }
  \overline{\mathbf Q}_\ell .
\]
The negative twist in this formula is the internal Hom from the positive
Tate sheaf into the unit.

Pullback along the separable-closure cover trivializes the degree-one Tate
sheaf. A compatible sequence of primitive roots of unity gives the
trivialization of the integral Tate module by
`upperStarMapModTateModuleIsoUnit`, and `upperStarExtendScalarsIsoUnit`
extends it to the coefficient ring. Since pullback is strong monoidal, the
same cover trivializes each nonnegative tensor power. On each member of a
pro-étale cover, the weakly étale internal Hom comparison identifies the
pullback of evaluation with evaluation of the pulled-back sheaf, up to
isomorphisms. Evaluation for the unit is invertible. The joint conservativity
`isIso_of_isIso_upperStar_map_of_cover` therefore makes the original
evaluation invertible.

For a finite-type \(k\)-scheme,
`AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleTateTwistTensorNegIso`
is the corresponding isomorphism for complexes concentrated in degree zero.
The positive Tate sheaf is locally free and hence flat. The derived tensor
with its degree-zero complex is computed by deriving its exact sheaf tensor
functor. This carries the single of the negative Tate sheaf to the single of
the ordinary tensor, which evaluation identifies with the single of the
unit. The isomorphism lifts along the fully faithful bounded constructible
inclusion. Braiding gives the other order of the tensor factors, so
`tensorRightEquivalenceOfTensorIso` yields
`AlgebraicGeometry.ProEtale.CondensedRing.arithmeticNegativeTateTwistCompPositiveIso`.
It identifies the negative twist followed by the opposite positive twist
with the identity functor.

The construction uses the Tate sheaves, cover, pullback and derived tensor
comparisons of weil-conjectures at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
