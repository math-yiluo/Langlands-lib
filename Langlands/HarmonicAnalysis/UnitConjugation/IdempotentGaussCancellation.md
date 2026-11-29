# Uniform cancellation on compact subgroups in a Gauss neighborhood

Let \(F\) be a nontrivially normed field that is a proper metric space and \(A\) a finite-dimensional normed \(F\)-algebra with ultrametric distance, its module topology and its Borel σ-algebra. Let \(e\) be an idempotent of \(A\). The Levi is the centralizer of \(e\), the upper corner is \(eA(1-e)\) and the lower corner is \((1-e)Ae\). `idempotentGaussCancellation` proves `IdempotentGaussCancellationStatement F e`: there is an open neighborhood \(U\) of the identity in the unit group of \(A\), the Gauss neighborhood, with the following property. For every compact subset \(K\) of \(U\), every compact subset \(Y\) of the Levi, every Schwartz–Bruhat test \(f\) on \(A\) and every \(\kappa\ge 0\) there is a constant \(C\ge 1\) such that the average

\[
\int_H f\bigl(c\,a\,k\,y\,k^{-1}a^{-1}c^{-1}\bigr)\,d\nu(k)
\]

vanishes whenever the data satisfy all of the following conditions.

- \(y\in Y\) is regular in \(A\), and \(\eta_A(y)\) is `adjointEta F (y : A)`.
- \(H\) is a compact subgroup of the unit group contained in \(K\), second countable with its Borel σ-algebra, and \(\nu\) is a finite right-invariant measure on \(H\).
- \(\mu\) is an additive Haar measure on the upper corner, \(c\) is a unit of \(A\) and \(a\) is a unit of the Levi.
- \(r>0\) and \(1-t\in H\) for every \(t\) in the upper corner with \(\|t\|\le r\).
- \(\delta\ge 0\) and \(\|a^{-1}za\|\le\delta\|z\|\) for every \(z\) in the upper corner.
- \(\|aza^{-1}\|\le\kappa\|z\|\) for every \(z\) in the lower corner.
- \(C\,\delta\,\|c\|\,\|c^{-1}\|\le\|\eta_A(y)\|\,r\).
- For every unit \(d\) of \(A\), the integral \(\int f\bigl(d(1-z)\,y\,(1+z)d^{-1}\bigr)\,d\mu(z)\) over the whole upper corner is zero.

The last hypothesis is required for every outer unit \(d\) and not only for \(d=1\): the proof applies it to units that depend on the point of \(H\).

On the Gauss neighborhood the lower-unipotent, Levi and upper-unipotent coordinates of `idempotentLocalGaussFactorization` are continuous, so the compact set \(K\) bounds the lower coordinates and the sizes of the Levi coordinates uniformly for all subgroups \(H\subseteq K\). The bound \(\kappa\) on the forward action of \(a\) on the lower corner carries the lower-unipotent factors of the points of \(H\) into a bounded set of units. Commuting these factors past \(a\) replaces \(c\) by outer units whose norm products are at most a fixed constant times \(\|c\|\,\|c^{-1}\|\). The cancellation `idempotentCompactAverageCancellation`, applied with these outer units, the contraction bound \(\delta\), the coefficient \(\eta_A(y)\) and the radius \(r\) of the ball of right translations, then gives the vanishing of the average.

This is the compact-coordinate step of Harish-Chandra, *Harmonic analysis on reductive \(p\)-adic groups*, Part VIII §8, in the proof of Lemma 53 and in Lemmas 54–57.
