# Rational basis normalization of special unitary Haar measures

A rational Lie algebra basis determines a volume at the identity by
declaring its coordinate volume to be one. Left translation extends
this volume to an invariant top form. Taking local absolute values
gives Haar densities. A change from trace density to basis density
divides at each place by the square root of the local norm of the
trace Gram determinant of the basis.

`IsTamagawaFiniteProduct.smul_localHaar` multiplies the factors in each
cylinder formula by a family with a positive product limit. The limit
then multiplies the finite adelic measure. Applied to the inverse finite
Gram factors, `IsTamagawaFiniteProduct.smul_inv_rationalGramFactor`
gives the real Gram factor as the finite adelic scale by the rational
product formula.

`realSpecialUnitaryBasisHaar` divides the real trace measure by the real
Gram factor. The exponential density theorem gives limit one for the ratio
of Haar volume to coordinate volume in shrinking boxes of the extended
basis. `realSpecialUnitaryBasisHaar_prod` shows that this real rescaling
and the finite adelic rescaling cancel in the real and finite product
measure.
