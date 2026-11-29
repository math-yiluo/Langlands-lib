# The bounded constructible arithmetic Gauss line

Let \(k\) be a finite field and \(\ell\) a prime different from the
characteristic of \(k\). Coefficients are in the algebraic closure
\(E\) of \(\mathbf Q_\ell\). Let \(n>0\) be an integer with a chosen
primitive \(n\)-th root of unity in \(k\), let \(\chi\) be any
character of \(\mathbf Z/n\) with values in \(E\), and let \(\psi\) be
any additive character of \(k\) with values in \(E\). Both characters
are allowed to be trivial.

The restriction of the affine Artin–Schreier line
\(\mathcal L_\psi\) to the punctured line, taken as a bounded
constructible complex by pullback along the open inclusion, is the
character line of the punctured coordinate in degree zero
(`boundedConstructiblePuncturedArtinSchreierLineObjIso`). Tensoring
with the degree-zero Kummer line \(\mathcal K_\chi\) gives the bounded
constructible integrand `boundedConstructibleGaussIntegrand`.

Let \(s\) be the structure morphism of the punctured line. Compact
pushforward along \(s\), followed by shift by one, gives
`boundedConstructibleGaussLine`, the complex
\[
  Rs_!\bigl(\mathcal K_\chi\otimes^{L}\mathcal L_\psi(x)\bigr)[1]
\]
on \(\operatorname{Spec} k\). The compactification is the one in the
arithmetic definition of `gaussLine`. Compatibility of compact
pushforward with the full inclusion of bounded constructible complexes
gives `boundedConstructibleGaussLineObjIso`, an isomorphism between
the underlying complex of `boundedConstructibleGaussLine` and
`gaussLine`.

Laumon 1987, Proposition (1.4.3.2)(i), p. 150, defines
\(G(\chi,\psi)\) as the compact cohomology in degree one of
\(\mathcal K_\chi\otimes\mathcal L_\psi\) on the punctured line over
an algebraic closure, with its Galois action; after the shift by one
this is degree zero of the complex above. That proposition proves rank
one and vanishing in the other degrees for a nontrivial \(\chi\) and a
nontrivial \(\psi\). This module constructs the complex for all
characters and proves neither rank nor concentration.
