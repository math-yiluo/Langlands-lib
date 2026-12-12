# Quotient measures in the tower coordinates of the Howe recurrence

Let \(F\) and \(D\) be \(p\)-adic fields in a tower \(F\subseteq D\subseteq
M\subseteq K\). Use \(F\)-coordinates on \(K\) and use the restricted tower
basis of \(K/D\) obtained from bases of \(M/D\) and \(K/M\). The upper matrix
\(\gamma\) represents multiplication by \(\delta a\), where
\(\delta\in D^\times\) and \(a\in K^\times\). The lower matrix \(z_0\)
represents multiplication by \(a\) in the restricted tower basis.

If \(\gamma\) is regular semisimple, `howeFactorizationRecurrenceMeasures`
takes a left and right Haar measure on its centralizer and constructs a
compatible quotient measure at \(z_0\). The lower ambient Haar measure gives
the standard maximal compact subgroup mass one. The two centralizer measures
have equal pushforwards to the upper group.

In the proof, restriction of scalars identifies the lower matrix with the
matrix of multiplication by \(a\) in the transported basis. Multiplying by
the commutant scalar \(\delta\) identifies the upper matrix. The continuity
of these commutant coordinates and `subfieldCommutantMeasures` give the
centralizer and quotient measures used in the compact germ descent.
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, VII.2](https://doi.org/10.4153/CJM-1991-049-5)
