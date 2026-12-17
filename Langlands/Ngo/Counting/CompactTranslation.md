# Frobenius and the component action

Let \(G\) be a commutative group scheme locally of finite type over a
finite field \(k\) of size \(q\), acting on a separated scheme \(X\) of
finite type over \(k\). For \(p\in G(\bar k)\), `geometricTranslation`
is the automorphism \(T_p\) of \(X_{\bar k}\) defined by the action.
For a prime \(\ell\) invertible in \(k\), `compactTranslation` is
the pullback \(T_p^*\) on \(H^i_c(X_{\bar k},\overline{\mathbf Q}_\ell)\).

Write \(c\) for projection to the quotient of geometric points by
the points of the neutral component, and \(\sigma\) for geometric
Frobenius on \(G(\bar k)\). In each integer degree
`CompactTranslationStatement` asserts that \(F=\texttt{compactFrobenius}\)
is bijective and that there is a representation \(\rho\) of this
quotient with
\[
 \rho(c(p))=T_p^*,\qquad F\rho(c(p))=\rho(c(\sigma p))F.
\]
The quotient need not be finite.

This formulation separates the geometric inputs to Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Propositions 8.1.6
and 8.1.13. Pullback reverses composition, and commutativity gives the
representation law. Applying `ConnectedFamilyStatement` to translations
by the geometric neutral component would identify their pullbacks with
the identity. The model Frobenius \(\Phi\) is a finite universal
homeomorphism, so the invariance in `GeometricCompactStatement` gives
bijectivity. The conjugation convention follows from the identity
\(\Phi\circ T_{\sigma p}=T_p\circ\Phi\). Indeed \(\Phi\) comes from the
\(q\)-power map on the model, and \(\sigma\) inverts the \(q\)-power
map on coefficients.
