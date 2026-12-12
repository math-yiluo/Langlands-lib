# Compact germ descent with compatible lower measures

Let \(K/F\) be a finite extension of \(p\)-adic fields of degree \(n+1<p\)
and \(E/F\) an unramified Galois subextension with norm character \(\kappa\).
Let \(D=F(\delta)\) and \(M=ED\). Suppose \(\delta\) is minimal over \(F\),
\(y\) is a principal unit, and \(\delta y\) generates \(K/F\).

`howeFactorizationCompactGermDescent` chooses integral upper coordinates
for multiplication by \(\delta y\). Integral bases of \(M/D\) and \(K/M\)
give lower coordinates for multiplication by \(y\) as a \(D\)-linear map.
For a regular semisimple upper matrix, a normalized upper group Haar
measure, a compatible quotient measure and trivial twist on the
upper centralizer, the theorem supplies a compatible lower quotient
measure. The lower group Haar measure gives the standard maximal compact
subgroup mass one, and the two centralizer Haar measures have the same
pushforward to the upper group through the commutant chart.

The proof applies `howeFactorizationRecurrenceMeasures` in the tower
basis and constructs additive Haar measures giving the two rings of
integers mass one. It then applies the compact germ recurrence to obtain
the expansions at slope \(d=\operatorname{ord}_{D}(\delta)\) upstairs and
slope zero downstairs, with the upper scaling element of order \(-d\).
The germ polynomials satisfy the signed Adams relation with exponent
\(f/\gcd([E:F],f)\), where \(f\) is the residue degree of \(D/F\).
The construction supplies the measure inputs to the recurrence of
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, VII.2](https://doi.org/10.4153/CJM-1991-049-5).
