# Centralizers and sums in the geometric exponential graph

This auxiliary calculation for the small exponential in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, uses the two matrix limits of `DiagramExpPair`. Its purpose is to split off the image of a covering exponential from a centrally shifted Lie vector.

Suppose that two matrix pairs have tangent matrices $A,B$ and exponential matrices $U,V$, respectively. If $A$ commutes with $V$, then it commutes with every scaled difference of powers of $V$ used to recover $B$. Continuity of multiplication and uniqueness of limits imply that $A$ commutes with $B$. The nonarchimedean Cauchy product formula applied to the two convergent matrix series gives $UV$ as the sum of the exponential series in $A+B$, by the binomial theorem on each antidiagonal. Here the matrix topology is the one induced by the maximum of the entry norms. The product argument works over the separable closure without a completeness hypothesis. Any matrix commuting with $A+B$ commutes with every summand and hence with $UV$.

For geometric graph pairs $(X,u),(Y,v)$, suppose $v$ fixes $X$ and $g$ fixes $X+Y$. In every matrix representation conjugation of the tangent matrix is the differential of the adjoint action. The preceding argument gives commutation of the images of $g$ and $uv$. Separation by matrix coefficients yields `product_commutes`.

`residual E X Y` is $E(X)E(-Y)$. Assume that $X,-Y$ belong to the exponential domain and $E(-Y)$ fixes $X-Y$. Equivariance and injectivity imply that $E(-Y)$ fixes $Y$, hence also $X$. Thus every geometric point fixing $X-Y$ commutes with the residual. Applying this to $E(-Y)$ itself gives `factorization`, with $E(-Y)^{-1}$ on the left and the residual on the right.
