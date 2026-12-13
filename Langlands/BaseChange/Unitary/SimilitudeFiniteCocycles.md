# Finite group cocycles and rational class representatives

This is the elementary transfer argument for a finite group of order $m$ with abelian coefficients $A$. For a multiplicative cocycle $z$, let $b$ be the product of its values. Permuting the factors by left translation gives $z(s)^m=b/s(b)$. Assume that $A/A^m$ and the $m$-torsion of $A$ are finite.

For each power class of $b$ that occurs, choose a reference cocycle with product $b_0$. Write $b=b_0 a^m$. Multiplying $z(s)$ by $s(a)/a$ gives the same $m$-th power as the reference value. The power class together with the resulting tuple of torsion ratios takes only finitely many values. Equality of these data gives an explicit coboundary between two cocycles. If such a coboundary suffices for rational twisted conjugacy, `nonempty_representatives_of_codes` yields the required finite representatives.
