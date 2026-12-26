# A rational comparison in the prescribed outer class

The independence of the sign in Kottwitz, *Sign changes in harmonic analysis
on reductive groups* (1983), pp. 291–292, uses comparisons between inner
twistings from a quasi-split form. The following derived descent assertion
allows two quasi-split source groups and keeps track of the outer class of
their comparison. It is a consequence of the realization of equivariant
based root datum isomorphisms for quasi-split groups together with the
criterion for a torus-fixing automorphism to be inner.

Let $G$ and $H$ be quasi-split over a field $F$ of characteristic zero and
let $\Omega$ be an algebraic closure. Suppose $E\colon G_\Omega\simeq H_\Omega$
is an isomorphism. For each $\sigma\in\mathrm{Gal}(\Omega/F)$, require that
$E$ followed by the inverse of its Galois conjugate be fppf-locally inner.
Here `Descent.pullIso` uses the canonical descent identifications on both
groups. `QuasiSplitAlignmentStatement` then gives an $F$-isomorphism
$e\colon G\simeq H$ such that $e_\Omega^{-1}\circ E$ is fppf-locally inner.
The assertion concerns the outer class. The original $E$ may vary under Galois.
