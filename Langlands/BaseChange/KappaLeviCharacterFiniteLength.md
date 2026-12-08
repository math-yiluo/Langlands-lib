# Determinant-twisted character densities of finite-length Levi representations

Let \(F\) be a characteristic-zero nonarchimedean local field, and let \(M\)
be a block Levi in \(\mathrm{GL}_n(F)\) with \(n>0\). For a circle-valued
character \(\kappa\) of \(F^\times\), an admissible finite-length complex
representation of \(M\), and an endomorphism covariant for the restriction of
\(\kappa\circ\det\), `KappaLeviCharacterFiniteLengthStatement` produces a
twisted character density. The same density works for every Borel Haar
measure on \(M\) and is locally constant at elements whose blocks are all
regular semisimple.

The proof uses the block Levi version of the irreducible character density
theorem derived from Henniart–Lemaire, *Formules de caractères pour
l’induction automorphe*, §2.7, pp. 50–51. For one Haar measure, the proof
forms the submodule of distributions represented by locally integrable
densities that are locally constant at blockwise regular semisimple points.
Addition and scalar multiplication of densities give the corresponding
operations on distributions. The first uses integrability of each density
against a compactly supported test function.
`twistedDistribution_mem_of_finiteLength_character` puts the twisted
distribution in this submodule because each covariant endomorphism of an
irreducible subquotient has such a density. Haar uniqueness and scaling
of both the twisted distribution and its integral extend the identity
with the same density to every Haar measure.
