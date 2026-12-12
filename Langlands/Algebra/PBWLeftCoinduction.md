# Extending coinduced maps in an adapted PBW basis

`pbwLeftCoinduction` implements the PBW extension in Vogan, *Representations of Real Reductive Lie Groups*, Proposition 6.3.5, printed pp. 348–351. A left-equivariant map from the ambient enveloping algebra to a module for the smaller enveloping algebra is free to take arbitrary values on the monomials of a complementary Lie basis.

The adapted PBW basis starts with the smaller Lie basis and ends with the complementary vectors. Each of its monomials is the product of a smaller enveloping monomial and a complementary monomial. Defining the map on this basis and then using linearity gives both the extension and the left covariance. The product formula also gives uniqueness.
