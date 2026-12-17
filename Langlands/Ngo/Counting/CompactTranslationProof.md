# Translation pullbacks through geometric components

`compactTranslationAction` proves `CompactTranslationStatement` using
`connectedFamily` and `geometricCompact`. Write \(Y=X_{\bar k}\), let \(T_p\) be left
translation on \(Y\) by \(p\in G(\bar k)\), and fix a degree \(i\).

## Triviality on the neutral component

`translationFamily` constructs a family for any parameter scheme
\(P\to G\) over the original base and any change of base. Write \(T\)
for the new parameter scheme and \(b\) for the universal group element
on it, obtained by composing the projection to \(P\) with \(P\to G\).
On the product with the new fibre scheme the automorphism is
\[
  (t,x)\longmapsto (t,b(t)\cdot x).
\]
The proof uses the adjunction `Over.mapPullbackAdj` to compute the
second projection on arbitrary test schemes. Naturality of the action
and the multiplication law give the inverse by replacing \(b\) with
\(b^{-1}\). For a section induced by a point of \(P\), the same
calculation and `relativeTranslation_apply` identify the restriction to
the section with relative translation by its image in \(G\).

Take \(P=G^0\) and extend scalars to \(\bar k\). The identity component
is locally of finite type, geometrically connected and separated
(`fieldSeparated`). It is quasi-compact by
`quasiCompact_of_locallyOfFiniteType_connected`. Thus \(T\) is connected
and separated of finite type. In `neutral_translation`, we apply
`connectedFamily` to the sections at a point of \(G^0(\bar k)\) and at
the unit. Their translations induce equal pullbacks on
\(H_c^i(Y,\overline{\mathbf Q}_\ell)\).

## Descent and Frobenius

`geometricCompact` gives the identity and composition rules for proper
pullback. Since \(T_q\circ T_p=T_{qp}\) and \(G\) is commutative, these
rules give \(T_1^*=1\) and \(T_{pq}^*=T_p^*T_q^*\). The kernel contains
the range of `neutralInclusion` by the preceding comparison.
`QuotientGroup.lift` therefore yields \(\rho(c(p))=T_p^*\) on the
component group, without any finiteness assumption on that quotient.

Let \(\Phi\) be the base change of the \(|k|\)-power Frobenius of \(X\).
It is a finite universal homeomorphism, so `geometricCompact` gives
bijectivity of \(F=\Phi^*\). For geometric Frobenius \(\sigma\), the
\(|k|\)-power map on \(\bar k\) cancels \(\sigma\) by
`geometricFrobeniusField_pow_inv` with exponent one. Hence the model
Frobenius on \(G\) takes \(\sigma p\) to \(p\). Under the base change
adjunction, applying \(\Phi\) to a test point amounts to precomposing
its adjoint by Frobenius on the test scheme. Naturality of Frobenius
and of the action therefore gives the scheme identity
\[
  T_p\circ\Phi=\Phi\circ T_{\sigma p}.
\]
Contravariant pullback gives \(F\rho(c(p))=\rho(c(\sigma p))F\).
