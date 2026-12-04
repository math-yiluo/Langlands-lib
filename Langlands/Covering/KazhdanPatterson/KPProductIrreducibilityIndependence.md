# Irreducibility for different realizations of one Kazhdan–Patterson product

The determinant parameter in `steinbergKPCocycle` separates as the
pointwise product of the parameter-zero cocycle and the determinant
twist. The diagonal formula then applies to the actual covers formed
in this way. The Hilbert symbol and its inverse are skew and have the
same left radical, namely the subgroup of \(n\)-th powers. The radical
calculation uses injectivity of the pairing after passing to the unit
power quotient.

`kpProduct_irreducibility_independent` applies these facts to normalized
induction of two realizations of the same metaplectic tensor product.
The uniqueness premise for the product with one central character
comes from `KPMetaplecticTensorProductStatement`. The comparison
theorem first transports between the two Levi comparisons and then
uses an ambient character to compare the two central characters.

The cover conventions and the compatibility of the central character
with ambient twists are from Kaplan, Lapid and Zou, Representation
Theory 27 (2023), §4 and Proposition 6.10.
[Journal article](https://doi.org/10.1090/ert/659)

`steinbergKPCocycle_eq_twist_zero` writes the cocycle at parameter `c` as the product of the parameter-zero cocycle and the determinant twist.
