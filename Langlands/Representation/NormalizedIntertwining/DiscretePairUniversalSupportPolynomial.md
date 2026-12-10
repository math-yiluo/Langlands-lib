# The two-block support polynomial over the algebra of unramified characters

The block determinant map has a continuous multiplicative section. It places
each specified determinant in the first diagonal entry of its block and sets
the other diagonal entries to one. In Lean, the section uses the continuous
product Levi isomorphism, and the formula for the determinant of a diagonal
matrix verifies the section property. The kernel of the block determinant
map is contained in the common norm kernel. Composing a Levi character with
the section therefore gives its factorization through the block
determinants. The parameter coordinates for the determinant characters then
give the surjectivity in `parameterMap_surjective`.

Let \(b_i\) be evaluation of the Levi character at the section of the tuple
whose entry in block \(i\) is a uniformizer and whose other entries are one.
At parameters \(s\), this regular function takes the value \(q^{-s_i}\).
The scalar on the open orbit for the second segment is the product of its
value at the trivial twist and \(b_{i'}^{\deg\Delta'}\). The root of the
factor for cut \(j\) is this scalar times the cut ratio at zero and
\((b_i b_{i'}^{-1})^{j\,\operatorname{rank}\Delta}\).

`discretePairUniversalSupportPolynomial` proves that specializing the
coefficients recovers `segmentPairFibreSupportPolynomial`. The proof uses
the determinant section to evaluate the two monomials, and
`spectralPoint_add_residue` to add the relative twist to the cut exponent.
The product is derived from the fibre cut scalars in
`DiscretePairGeometricScalarRatio` and the support filtration argument in
`DiscretePairFibreSupportPolynomial`. This is a step in the support approach
to the operator denominator in the simple-pole result of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.4(i), printed
pp. 611–612.
