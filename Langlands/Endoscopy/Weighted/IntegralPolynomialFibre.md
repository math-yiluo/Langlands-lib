# A polynomial fibre on the normalization

Take a ring $A$ with fraction field $E$, a finite Galois extension $L/E$,
and the integral closure $B$ of $A$ in $L$. Let $k$ be a field of coefficients
in $A$. For a polynomial map $f$ over $k$ between two copies of affine
$n$-space, `IntegralPolynomialFibre E f x y` records two conditions on
$x\in B^n$ and $y\in A^n$. The point $x$ has trivial stabilizer in
$\operatorname{Gal}(L/E)$, and $f(x)=y$. Both are checked in $L$.

Assume $A$ is Dedekind. Let $q$ be a maximal ideal of $B$, and let a polynomial
$D$ over $k$ be divisible by the square of the Jacobian determinant of $f$.
If $D(x)$ comes from an element of $A$ with a simple zero at $q\cap A$,
`IntegralPolynomialFibre.ramification_le_two` gives $e(q/(q\cap A))\le 2$.

The normalization is Dedekind, and the Galois action on $L$ restricts to
a Galois action on $B$ over $A$. Use the composite $k\to A\to B$ for the
coefficient map. Evaluation commutes with inclusion into $L$ and with each
conjugate of that inclusion. Therefore all conjugates of $x$ have the same
image in $B^n$. Injectivity of the inclusion also gives $D(x)$ in $B$ as
the image of the given base element. Evaluating the polynomial divisibility
in $B$ now gives the last hypothesis of `jacobian_ramification_le_two`.
