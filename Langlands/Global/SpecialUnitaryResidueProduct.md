# Normalized counts in product Hermitian residue charts

An involution-compatible coefficient ring equivalence to a product of
commutative rings transports a Hermitian form to the coefficient product.
The equivalence `hermitianResidueProductEquiv` uses `coefficientEquiv`
for this transport and `specialUnitaryPiEquiv` to identify the
determinant-one isometries with the product of the isometries of the
projected forms.

The theorem `normalizedFiniteGroupOrder_hermitianProduct` counts the
product using `Nat.card_pi`. If the factor sizes are \(q^{f_i}\), then
their normalizing powers \((q^{f_i})^d\) multiply to \(q^{(\sum_i f_i)d}\).
Thus the count normalized over the common base field is the product of
the normalized factor counts.

For split factors, `normalizedFiniteGroupOrder_splitHermitian` identifies
the normalized count with the Euler factor of sign \(1\), using
`HermitianMatrix.splitEquiv` and the special linear count.
For a quadratic finite-field factor with its field involution,
`normalizedFiniteGroupOrder_specialUnitary` in `SpecialUnitaryResidueVolume`
gives the Euler factor of sign \(-1\).
