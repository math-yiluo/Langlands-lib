# Conjugacy of compact Cartan subalgebras

`exists_conjSubalgebra_eq_of_isCompactCartan` proves that any two compact Cartan subalgebras
are conjugate under the maximal compact subgroup. It uses the positive involution trace
form \(B\) and the existence of regular elements \(X,D\) in the two Cartans.

The function \(k \mapsto B(\operatorname{Ad}(k)X,D)\) attains a maximum on the compact
subgroup. At a maximizer, put \(Y=\operatorname{Ad}(k)X\) and \(Z=[Y,D]\). Both \(Y\) and
\(D\) belong to the compact Lie algebra, so \(Z\) does too. Differentiating along left
multiplication by \(\exp(tZ)\) gives \(B([Z,Y],D)=0\). The trace adjoint identity and
\(Y^\dagger=-Y\) turn this pairing into \(B(Z,Z)\). Positivity gives \([Y,D]=0\).

Regularity of \(D\) puts \(Y\) in its Cartan, which is abelian. Pulling back its
elements by \(\operatorname{Ad}(k)^{-1}\) places them in the adjoint kernel of \(X\),
its Cartan. This inclusion is equality because the two Cartans have the same dimension.
