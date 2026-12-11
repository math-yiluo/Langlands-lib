# Integral conjugacy of regular similitudes in unramified charts

`chartIntegralUnits` is the subgroup of the rational completion algebra's
units whose chart coordinates and inverse chart coordinates lie in
`integralMatrices`. It is the unit group of the pullback of that matrix
order along `chartEquiv`.

At a rational prime unramified in the CM field, the matrix chart supplies
an involution on a product of matrix rings over the completed fields.
`exists_unitary_integralMatrixUnits_conj_eq_of_same_multiplier` gives an
integral unitary conjugator between two integral units of equal central
multiplier when they are conjugate in the ambient unit group and the first
is integral regular.

The proof applies `exists_unitary_subalgebraUnits_conj_eq_of_same_multiplier`
to the product of the integral matrix orders. The unramified scalar
difference supplies central integral elements whose product after taking
the involution difference is one. Integral regularity supplies the ordinary
coset condition and commutativity of the integral centralizer.

`exists_unitary_chartIntegral_conj_eq_of_same_multiplier` transports this
result through `chartEquiv`. The chart sends the rational local multiplier
to scalar matrices, and the transported adjoint agrees with the matrix
involution. Both the resulting unitary conjugator and its inverse have
integral matrix entries.
