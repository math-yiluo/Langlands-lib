# Weights of a common Frobenius power on a semiabelian model

Consider a split semiabelian presentation of $J$ over a field $k$, with a model of $J$ over a finite subfield $F$. Assume `HasModelFrobeniusPower` for the chosen model and a prime $\ell$ nonzero in $k$. Fix an algebra structure on $\mathbb C$ over $\mathbb Q_\ell$.

`exists_hasSemiabelianWeights` gives a positive integer $n$ such that the $n$-th power of the arithmetic model action on the rational Tate module, extended to complex coefficients, satisfies `HasSemiabelianWeights` for $Q=|F|^n$ and the complexified toric map. This means that the action is semisimple, its $Q$-eigenspace equals the toric image, it has no eigenvalue $1$, and every eigenvalue different from $Q$ is a Weil number of weight one for $Q$.

First `rationalTate_exact` proves exactness at the middle Tate module. The integral sequence for the scheme-theoretic kernel is exact there, and tensoring with $\mathbb Q_\ell$ preserves exactness by flatness. The torus isomorphism in the presentation preserves the image, as is seen by applying the Tate functor to its inverse and composing.

Compose the quotient map with the linear equivalence to the Tate module of the finite field abelian model. The common power formulas give an intertwiner whose kernel carries the scalar $Q$. Exactness and the scalar kernel condition persist over $\mathbb C$. The target action is a positive power of scheme Frobenius on an abelian variety. The theorem `rationalTateFrobenius_pow_isSemisimple_and_hasWeilEigenvalues` supplies semisimplicity and the weight-one condition with the same $Q$, by equality of the two field size powers.

Since $Q>1$, an eigenvalue whose squared norm is $Q$ differs from both $Q$ and $1$. The scalar kernel criterion now gives semisimplicity on the middle space and identifies the $Q$-eigenspace with the kernel. Every eigenvector of different eigenvalue maps to an eigenvector on the abelian part, yielding the remaining assertions.
