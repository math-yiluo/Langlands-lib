# Sums weighted by the Galois invariant of a real rotation

Fix a strongly regular rotation in a signed elliptic chart $E$ with $m+1$ planes. Write $C$ for the rational classes in its geometric orbit as defined by the [Galois datum](ProductRealRotationDatum.md) and $A$ for the group of dual signs modulo diagonal signs. The set $C$ is finite by the [signature parametrization](ProductRealRotationKernel.md).

## Weights

`classWeight` associates a character $w_c$ of $A$ to each $c\in C$ by applying `rotationLabel` to its sign assignment. These characters separate classes. At the class of a right transporter $x$, `classWeight_class` identifies $w_c(\bar t)$ with the ordinary torus pairing of the Galois invariant of $x$ with a sign representative $t$. Indeed the kernel equivalence sends the assignment $r$ back to the class of $r/z$ in the chart, where $z$ denotes the reference signs.

The [comparison on real endpoints](ProductRealRotationClasses.md) identifies this character with that of the ordinary cocycle of $x^{-1}$. For a normalized twisted pairing, `classWeight_lift` allows any twisted cohomology class projecting to the ordinary invariant, evaluated at $(t,1)$. This follows from [factorization through ordinary cohomology](RealEllipticOrdinary.md). The opposite pairing with sign arguments $t,r/z$ and remaining arguments $0,1$ gives the same weight by `classWeight_opposite`.

## Inversion

For $f:C\to\mathbb C$ define

$$
F(t)=\sum_{c\in C} w_c(t) f(c),\qquad t\in A.
$$

At the identity this is the unweighted sum. Reindexing by the sign equivalence gives `classTransform_eq`. The [orthogonality calculation](ProductRealRotationFourier.md) then yields

$$
f(c)=2^{-m}\sum_{t\in A} w_c(t) F(t).
$$

The weights are self-inverse. The normalization is the reciprocal of the order of $A$, even when the allowed assignments account for only a subset of its characters. In particular the transform is injective, and $f$ is constant of value $b$ exactly when $F(t)$ is $b$ times the sum of the allowed characters at every $t$.

`real_inversion` applies this formula to a function on the real special orthogonal classes, using the character of any transporter extending the given real endpoint. This is a finite identity on a single geometric orbit. It makes no assertion about the normalization of orbital integrals.
