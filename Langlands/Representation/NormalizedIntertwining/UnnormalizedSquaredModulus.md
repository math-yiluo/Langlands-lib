# The squared-modulus identity on the common Levi

`squaredModulusCompatibility` proves the modulus condition of the standard
intertwining integral for \(P=MU\) and \(P'=MU'\),
\(\delta_U(m)\delta_{U'}(m)=\delta_{U\cap U'}(m)^2\).
The three characters can be compared on diagonal matrices by the
diagonal comparison for characters of the product of general linear groups.

For a diagonal matrix the modulus of a radical is the product of the
absolute values of its root quotients. The signed permutation carries the
diagonal to the permuted diagonal. For pairs in both radicals the same
factor occurs twice, and for pairs in opposite orders the factors are
reciprocals. `root_products_balance` gives the resulting equality with the
square of the product over the intersection. This supplies the normalization
identity used in the convergence and rationality argument.
