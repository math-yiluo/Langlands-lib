# Invariance of the dual-centre factor

Let $M,N$ be integral Galois modules over a number field with open action
kernels, and let $L:M\to N$ be an equivariant linear equivalence. The
complex points of the associated diagonalizable groups are the characters
of these modules with values in $\mathbb C^\times$. Pullback by $L$ takes
characters of $N$ to characters of $M$.

`CentreTransportStatement` asserts that pullback identifies the component
groups of the fixed points and induces an additive equivalence on the
kernels of localization in continuous degree-one cohomology. Consequently
the quotient of their cardinalities, `Coefficient.tauOne`, is unchanged.
The formula uses `Nat.card` and rational division. The assertion does
not assert finiteness for arbitrary modules.

For the character modules of dual centres this is the invariance needed
when changing the inner form of a centralizer at a rational lift in
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.6,
pp. 394–395. The formulation uses the complex topology to form components
and discrete coefficients for Galois cohomology.
