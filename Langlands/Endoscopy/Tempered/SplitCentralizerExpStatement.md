# Exponentiation in the split regular centralizer

For the split symplectic or split odd special orthogonal group over a field of
characteristic zero, let $Y$ be the sum of the negative simple vectors with
arbitrary nonzero coefficients. `pointCentralizer Y` is the subgroup of
classical group points commuting with $Y$ in the defining representation.

`SplitCentralizerExpStatement` asserts that each member of the Lie centralizer
has $d$-th power zero, where $d$ is the size of the matrices. The finite
matrix exponential is an injective homomorphism from the additive Lie
centralizer to `pointCentralizer Y`. Its image is exactly the elements with
diagonal entries all one. Every diagonal entry of every element of the point
centralizer is either one or minus one.

This is a derived matrix calculation for the regular nilpotent orbit in
[Atobe et al., Appendix D.3 and D.5](https://arxiv.org/abs/2410.13504v3),
pp. 186 and 189–191. It supplies algebraic coordinates for relating the Lie
centralizer determinant to Haar measure on the stabilizer. No topological
or measure identity is part of this statement.
