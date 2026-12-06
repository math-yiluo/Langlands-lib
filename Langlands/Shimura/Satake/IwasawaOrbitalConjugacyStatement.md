# Conjugation of discrete orbital supports

Let \(\nu\) be an Iwasawa valuation of a group \(G\) with level \(K\).
Suppose the cocharacter representatives \(t_\ell\) lie in the Borel,
multiply according to addition of \(\ell\), and have valuation \(\ell\).
For a Hecke function \(a\), `IwasawaValuation.orbitalSupport` is the set
of cosets \(gK\) of valuation zero for which \(a(g^{-1}dgK)\) is nonzero.
The evaluation uses any representative of the coset because the
Hecke function is bi-invariant under \(K\).

`IwasawaOrbitalConjugacyStatement` asserts that for a point \(d\) commuting
with the representatives, its orbital support is equivalent to that of
\(wdw^{-1}\) whenever conjugation by \(w\) permutes the representatives.
The valuation-zero slice models the quotient of \(G/K\) by cocharacter
translations. The orbital integral underlying this adaptation is defined
in Cartier, *Representations of \(p\)-adic groups: a survey*, Corvallis I
(1979), §4.1, equation (14) and Lemma 4.1 (printed p. 146).
The normalizer change of variables is in §4.2, proof of Theorem 4.1,
step (B) (printed pp. 147–148).
