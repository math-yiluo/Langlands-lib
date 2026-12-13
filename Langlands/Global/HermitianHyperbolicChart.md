# Coordinates on a Hermitian fiber

For an algebra with involution $\sigma$ over a characteristic-zero field, adjoin a hyperbolic plane to a function $q$ with symmetric values. The motivation is the isotropic extension in A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), §54. The coordinates here come directly from the equation of the level set.

`hyperbolicValue` is $q(x)+\sigma(y)z+\sigma(z)y$. For fixed $x$, invertible $y$ and symmetric level $i$, `hyperbolicFiberEquiv` identifies the possible $z$ with the negative eigenspace of $\sigma$. Indeed $\sigma(y)z$ has symmetric part $(i-q(x))/2$ and arbitrary skew part $w$. The map `hyperbolicLast` recovers $z$ by left multiplication by $\sigma(y)^{-1}$. The two inverse identities use the reversed multiplication law and the decomposition into symmetric and skew parts.

`hyperbolicLast_smul` shows that dilating $x,y$ by a scalar unit $t$ and $i,w$ by $t^2$ dilates $z$ by $t$ whenever $q(tx)=t^2q(x)$. This calculation also applies on the zero fiber.
