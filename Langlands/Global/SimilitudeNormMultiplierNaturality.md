# Change of coefficients for the norm and multiplier

Let \(k\subset F\subset E\) be fields with \(E/F\) separable quadratic.
For a commutative \(k\)-algebra \(R\), the restricted target consists of pairs
\((x,c)\) with \(x\in(E\otimes_F(F\otimes_k R))^\times\) and \(c\in R^\times\)
satisfying \(x\bar x=c^n\) after scalar extension. The map
`restrictedNormMultiplierTargetMap` for a \(k\)-algebra homomorphism
\(f:R\to T\) extends \(f\) through the two tensor factors in the norm
coordinate and applies \(f\) to the multiplier. It preserves the defining
equation because these extensions commute with conjugation and scalar
inclusion. The identity and composition laws follow coordinatewise from the
corresponding laws for tensor-product maps.

For a central simple \(E\)-algebra \(B\) with the compatible involutions over
\(k\) and \(F\) used by `restrictedNormMultiplierMap`, the change of
coefficients commutes with the map from similitude points to the restricted
target for \(n=\operatorname{deg}(B)\). The reduced norm component follows
from `relativeNorm_naturality` and naturality of the tensor identification
\(R\otimes_k B\simeq (F\otimes_k R)\otimes_F B\). The multiplier component
sends \(c\) to \(f(c)\) in both compositions.

For a finite-dimensional simple rational algebra with a second-kind
involution, the rational target uses the actual center and its fixed field.
`rationalNormMultiplierMap_naturality` and
`rationalTwistNormMultiplierMap_naturality` specialize the same diagram to
the involution and to each hermitian twist, using the common coefficient
map `rationalNormMultiplierTargetMap`.
