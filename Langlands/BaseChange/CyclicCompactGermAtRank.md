# Compact germ expansions at a prescribed positive rank

Let \(E/F\) be an unramified Galois extension of \(p\)-adic fields
of degree \(r\), and let \(\kappa\) be a continuous character of
\(F^\times\) with the norm subgroup as kernel. Use rank \(n=brs>0\),
a uniformizer of \(F\), and coprime slope numerator \(a\) and
denominator \(b\). At any regular semisimple point of \(\mathrm{GL}_n(F)\)
in the compact slope set for a scalar of order \(-a\), the determinant-weighted
orbital integral on bi-Iwahori tests has a compact expansion in the partition
Steinberg traces indexed by partitions of \(s\). The orbital integral is zero
when the determinant character is nontrivial on the centralizer. When it is
trivial, `kappaTrivialCentralizerRestriction` gives conjugacy into the embedded
\(\mathrm{GL}_{bs}(E)\) of Waldspurger III.4.
The additive measure gives the integer ring volume one. The group
measure gives the standard maximal compact subgroup volume one, and
the quotient measure is compatible with the group and centralizer
Haar measures.

`IsCyclicCompactGermExpansion` includes the trace normalization
at this slope. For the rotation tests the trace pairing with
any coefficient family is its shape pairing times
\((-1)^{na-as}\). The orbital expansion pairs the germ coefficients
with the same twisted traces applied after the compact slope cutoff.

The proof uses the faithful action of the Galois group on the upper
residue field to choose a cyclic generator. The unramified norm
criterion identifies the character kernel with divisibility of
the order by \(r\). Splitting the prescribed rank as a successor
then gives the compact expansion and trace normalization from
`cyclicCompactGermExpansion`.

This is the pointwise compact expansion of Waldspurger III.4 (pp. 860–861)
with the rotation normalization of V.11 (pp. 877–878). VII.2 (p. 887)
applies that expansion at the lower Howe rank. [Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
