# The determinant-weighted elliptic coefficient integral

Let \(F\) be a nonarchimedean local field of characteristic zero and
\(G=\mathrm{GL}_n(F)\) with \(n>0\) and center \(Z\). Let \(\pi\) be an
irreducible supercuspidal representation with formal degree \(d\) for a Haar
measure on \(Z\backslash G\). Suppose that \(\kappa\) is a locally constant
unitary character of \(F^\times\) trivial on determinants of central
elements and that \(A\) is a nonzero operator with
\(\pi(x)A=\kappa(\det x)A\pi(x)\).
At a regular elliptic element \(\gamma\), the inverse-weighted integral
of the coefficient \(\ell(\pi(x^{-1}\gamma x)A v)\), for a vector \(v\) and
a smooth functional \(\ell\), is absolutely convergent over
\(Z\backslash G\) and equals
\(d^{-1}\ell(v)\Theta^A_\pi(\gamma)\). Here \(\Theta^A_\pi(\gamma)\)
represents the twisted distribution with convention
\(f\mapsto\operatorname{tr}(\pi(f)A)\) on a neighborhood of \(\gamma\).

This adapts the supercuspidal coefficient formula of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, Introduction §g,
formula (a), printed pp. 36–37. The intertwiner and trace convention are
those of Henniart–Lemaire, *Intégrales orbitales tordues sur GL(n,F) et corps
locaux proches*, §4.2, printed pp. 1252–1254. Their §1.4, printed p. 1236,
defines an orbital integral \(\Lambda_\kappa^G\) with weight \(\kappa(\det x)\)
on \(x^{-1}\gamma x\). For \(\psi(g)=\ell(\pi(g)Av)\), unitarity of \(\kappa\)
identifies the inverse-weighted integral of \(\psi\) with
\(\overline{\Lambda_\kappa^G(\overline{\psi},\gamma)}\) for the same measure.
When \(\ell(v)=1\), this gives
\(\Lambda_\kappa^G(d\,\overline{\psi},\gamma)
=\overline{\Theta^A_\pi(\gamma)}\), with the character conjugation of
Corollary 4.2.4.

For a test \(f\) supported sufficiently
near \(\gamma\), apply Schur orthogonality to the finite-rank operator
\(\pi(f)A\). A common compact open subgroup for the bi-invariance of \(f\)
can be chosen in the kernel of \(\kappa\circ\det\), so the coefficient
functionals in the finite-rank decomposition after composition with \(A\)
are smooth. Conjugation of \(A\) by \(\pi(x)^{-1}\) contributes the inverse
weight. Uniform compact support of the conjugate coefficient near an elliptic
element allows the two integrations to be exchanged. Choosing a smooth
functional with nonzero value on a vector identifies the resulting constant
with the twisted character value. Repeating the test with any other vector
and functional gives the stated integral. The argument works in
characteristic zero at ramified as well as unramified induction places.

- Deligne–Kazhdan–Vignéras, `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`.
- Henniart–Lemaire, `henniart-lemaire-2006-integrales-orbitales-tordues-corps-proches`,
  SHA-256 `c420f6c8e430f5cb2fbac12847cb2e6a6ab6e4c48a7e7015e694aef12a7a3e95`.
