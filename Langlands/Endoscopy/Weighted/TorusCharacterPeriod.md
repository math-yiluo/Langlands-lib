# Persistence of rational characters

Let \(T\) be a torus over \(F\) and let \(\Omega\) be the separable
closure of \(F\). The module defines `TorusOrders.characterPeriod`
to be a positive integer \(m\) such that every absolute Galois
automorphism acts on \(X^*(T_\Omega)\) with order dividing \(m\).
For a finite Galois extension \(E/F\) inside \(\Omega\) of degree
\(n\equiv 1\bmod m\), `TorusOrders.surjective` proves that every
rational character over \(E\) extends from one over \(F\).

The construction uses the finite generation and smoothness results
for absolute characters of groups of multiplicative type. By
`discreteGaloisFiniteFactorization`, the action factors through the
Galois group of a finite Galois extension. Its cardinality gives a
possible period by Lagrange's theorem.

Given a character over \(E\), extend it to \(\Omega\) and identify
the two base changes by `characterTowerEquiv`. For any
\(\sigma\in\operatorname{Gal}(\Omega/F)\), the restriction of
\(\sigma^n\) to \(E\) is trivial by Lagrange's theorem. Equivariance
of the tower isomorphism therefore shows that \(\sigma^n\) fixes
the geometric character. Its action agrees with that of \(\sigma\)
by the choice of \(m\), so the character is invariant under the
whole absolute Galois group. `galoisInvariantLattices` supplies an
\(F\)-character with this geometric image. Compatibility of character
extension in the tower and injectivity of extension from \(E\) to
\(\Omega\) identify its restriction to \(T_E\) with the given character.
