# The central quotient of a twisted standard Levi

`Langlands.Endoscopy.MW.CenterQuotientStatement` states the central
quotient formula of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.3 (2), p. 61, with the
determinant in the omitted-root coordinates of their proof.

Fix the based root datum and standard Levi \(J\subseteq\Delta\) of
`StandardLevi`, with a finite group \(\Gamma\) preserving the pair.
Let \(\theta\) be a based automorphism of finite order preserving
\(J\) and commuting with \(\Gamma\). The two centers \(Z_M,Z_G\)
are taken in the common complex dual torus. Put
\(\Omega=\Gamma\backslash(\Delta\setminus J)\) and write \(\sigma\)
for the permutation of \(\Omega\) induced by \(\theta\).

The action of \(\theta\) on \(Z_M^\Gamma\) transforms the evaluation
coordinates \(b\) of `StandardLevi.eval` by
\(b\mapsto b\circ\sigma^{-1}\). Every invariant assignment
\(b:\Omega\to\mathbb C^\times\) lifts to \(Z_M^{\Gamma,\theta}\).

`LeviTwist.difference` sends \(z\) to \(z/\theta(z)\) on
\(Z_M^\Gamma\). `LeviTwist.comparison` is the natural map
\[
 \frac{Z_M^{\Gamma,\theta}}{Z_G^{\Gamma,\theta}}
 \longrightarrow
 \frac{Z_M^\Gamma}{Z_G^\Gamma(1-\theta)Z_M^\Gamma}.
\]
It is surjective with finite kernel. On the free integral module
\(X=\mathbb Z^{(\Omega)}\), let \(d(e_o)=e_o-e_{\sigma^{-1}o}\).
The kernel has order
\[
 \left|\det\bigl((d|_{dX})\otimes_{\mathbb Z}\mathbb R\bigr)\right|.
\]
The use of \(\sigma^{-1}\) expresses the action by pullback on
characters. The image lattice \(dX\) represents \(X/\ker d\).
This describes the determinant with the fixed directions removed,
entirely in the dual root datum.
