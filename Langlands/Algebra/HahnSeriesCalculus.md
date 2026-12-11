# Finite products of summable Hahn series families and coefficient derivations

`hahnProductFamily` uses the binary product of summable families to form a finite product with independent summation indices. Induction on the number of factors shows that its sum is the product of the sums. The empty product is the family with its sole term equal to one.

An algebra homomorphism of coefficient rings acts coefficientwise on Hahn series. A coefficient derivation also acts coefficientwise. Its application can only shrink support, so the two products in its Leibniz rule have coefficient sums over the antidiagonal of the original supports. Applying the Leibniz rule to this finite sum proves the rule for Hahn series. The same coefficientwise construction commutes with the sums of summable families.

These are consequences of the binary multiplication and finite coefficient sums in Mathlib's `HahnSeries.Summable`. They give a formal way to differentiate a product of geometric series and evaluate its coefficients.
