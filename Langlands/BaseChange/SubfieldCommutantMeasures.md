# Centralizer measures in subfield commutant coordinates

Let \(D/F\) be a field extension acting on \(F^n\) and let \(C\) be the
subgroup of \(\mathrm{GL}_n(F)\) commuting with the action. Suppose that
\(\theta:C\to\mathrm{GL}_t(D)\) is a topological group isomorphism and
\(\gamma=\delta\,\theta^{-1}(z)\) is regular semisimple in \(\mathrm{GL}_n(F)\),
where \(\delta\in D^\times\) acts by scalar multiplication.

`subfieldCommutantCentralizerEquiv` identifies the centralizer of \(z\) with
that of \(\gamma\). The inverse commutant coordinates embed the lower
centralizer into the upper one because the scalar action commutes with every
element of \(C\). Regular semisimplicity puts the entire upper centralizer
inside \(C\), which gives surjectivity.

`subfieldCommutantMeasures` pushes the upper centralizer Haar measure through
the inverse of this equivalence. Given an ambient Haar measure on
\(\mathrm{GL}_t(D)\) and the topological hypotheses of the statement, quotient
measure existence then gives a compatible lower quotient measure. Both Haar
measures on the centralizers push forward to the same measure on
\(\mathrm{GL}_n(F)\).

This construction supplies the equal centralizer measures used in the
descent of compact germ expansions. [Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, VII.2](https://doi.org/10.4153/CJM-1991-049-5)
