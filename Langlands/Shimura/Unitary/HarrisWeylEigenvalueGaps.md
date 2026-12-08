# Weyl discriminants in eigenvalue coordinates

The diagonal Weyl discriminant is a product over ordered pairs of distinct indices, including pairs whose diagonal entries coincide. Taking its norm replaces each factor by the corresponding eigenvalue gap divided by the modulus of the denominator eigenvalue. Every denominator occurs \(n-1\) times in rank \(n\), so their product is one if the determinant has modulus one. Pairing the two orders of each gap gives the square root formula `harrisDiagonalWeylEigenvalueGaps`.

For split eigenvalues \(e^t\) and \(e^{-t}\) with \(t\ge 0\), their gap is \(2\sinh t\). For any compact phase \(u\) of modulus one, the identity
\[
(e^t-u)(e^{-t}-u)=-2(\cosh t-\operatorname{Re}u)u
\]
combines the two gaps to \(u\). `harrisSplitWeylEigenvalueGaps` gives the resulting product of the split gap, the combined gaps to the compact phases, and the gaps among those phases.
