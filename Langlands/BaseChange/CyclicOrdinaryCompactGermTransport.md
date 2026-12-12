# Ordinary compact germs with transported measures

`cyclicOrdinaryCompactGermAtRank` specializes compact germ existence to the
identity field extension and the trivial character. It chooses the additive
Haar measure that gives the integers volume one and uses the given group,
centralizer and quotient measures.

`cyclicOrdinaryCompactGermTransport` starts with a slope-zero ordinary
expansion over \(E\) and a \(p\)-adic field isomorphism \(F \simeq E\).
The inverse entrywise group isomorphism transports the ambient Haar measure,
the centralizer Haar measure and the quotient measure. The standard maximal
compact subgroup retains volume one, and the transported quotient measure is
compatible with the two transported Haar measures.

The proof constructs an expansion over \(F\) with these measures. Mapping
its quotient measure forward recovers the original measure, so
`cyclicOrdinaryGermFieldTransport` identifies its coefficients with those
of the expansion over \(E\). This gives the ordinary expansion used when
comparing the two lower fields in Waldspurger VIII.1(i).
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5)
