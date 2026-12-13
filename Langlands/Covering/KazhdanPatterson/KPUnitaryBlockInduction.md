# Unitary twists of normalized induction from discrete factors

`KPDiscreteBlockFactor` names the condition on each genuine block representation
in `KPSquareIntegrableProductTemperedStatement`. It is irreducible and
square-integrable modulo the centre for every Haar measure on the central
quotient.

Suppose a genuine representation of the covered Levi is a metaplectic tensor
product of such factors. Fix real block exponents $a_i$. For every group
homomorphism $u : \mathbb C^\times \to \mathbb C^\times$ with values of
norm one, `tempered_unitaryBlockInduction` proves that normalized induction
after twisting the Levi by $u(\prod_i |\det g_i|^{a_i})$ is tempered modulo
the centre for every quotient Haar measure. The theorem uses the family of
Kazhdan–Patterson cocycles and local splittings of the product theorem.

The proof applies `IsGenuineMetaplecticTensorProduct.blockComposedPowerTwist`
to express the twisted Levi as a tensor product again. Each block twist
preserves irreducibility. Twist its unitary central character and use
`UnitaryCentralCharacter.coefficientNorm_unitaryTwist` to reduce each
integrability assertion to the original one via the smooth dual twist
equivalence. Now `kpSquareIntegrableProductTempered` applies with the
identity isomorphism as witness for the induced product.
