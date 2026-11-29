# Brackets of actual Lie weight vectors

`Langlands.GroupScheme.Lie.WeightSpaceBracketStatement` takes an affine
locally finite-type group scheme `G` over a field `k` and a homomorphism from
any commutative `k`-group scheme `T` into `G`. If two Lie vectors have
character weights `a` and `b` for the adjoint action through that
homomorphism, their bracket belongs to the weight space for `a + b`.
Each character equation is tested on every commutative `k`-algebra. In the
case of a split maximal torus, this is the sum-of-weights step in the
Chevalley root-vector calculation in V. Platonov and A. Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 387–388.

A faithful matrix representation identifies the tangent bracket with the matrix commutator on every test algebra. Constant-point conjugation of tangent vectors becomes conjugation of their matrices, which preserves commutators. The two character equations therefore give the bracket equation with coefficient the product of the character values, which is the value of `a + b`.
