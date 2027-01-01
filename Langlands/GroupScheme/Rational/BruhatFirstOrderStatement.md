# The first-order term of the normalized Bruhat sum

Let $G$ be connected reductive over a finite field $k$ of order $q$, of Lie
dimension $d$. Suppose the centralizer of a maximal split torus $S$ is a
maximal torus $T$ of Lie dimension $r$. Choose a generic cocharacter of $S$.

`multiplicityOneSimpleRootCount` counts the simple relative roots for this
choice that have one-dimensional adjoint weight space over $k$. Denote it
by $m$. Then `BruhatFirstOrderStatement` asserts
$$
\frac{\#G(k)}{q^d}
= \frac{\#T(k)}{q^r}\left(1+\frac{m}{q}+E\right),
\qquad 0\le E\le \frac{d!}{q^2}.
$$

The formula comes from the weighted inversion description of Bruhat cells.
After reversing the chamber, the summands of the normalized Weyl sum are
$q^{-L(w)}$. The [relative Coxeter realization](RelativeWeylCoxeterStatement.md)
and the [multiplicity formula for multipliable roots](MultipliableRelativeRootMultiplicityStatement.md)
identify the terms with $L(w)=1$. Bounding the number of terms by the
number of permutations of the relative roots gives the stated remainder.
