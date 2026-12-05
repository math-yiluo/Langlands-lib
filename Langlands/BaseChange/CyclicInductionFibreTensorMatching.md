# Cyclic induction matching on a completed tensor product

Let \(K\subset L\) be number fields, let \(p\) be a finite place of \(K\), and set
\(D=K_p\otimes_K L\) with its \(K_p\)-module topology. Suppose \(K_p\) and \(D\)
are identified with \(F\) and \(E\) by bicontinuous field isomorphisms \(\phi\)
and \(\psi\) that respect the scalar maps. The identification \(\psi\) also
intertwines the tensor extension of the specified \(K\)-automorphism of \(L\)
with the specified \(F\)-automorphism of \(E\).

`CyclicInductionFibreTensorMatchingStatement` uses a \(K_p\)-basis of \(D\) and
an arbitrary \(F\)-basis of \(E\), each indexed by \(\operatorname{Fin}(d)\).
It gives coordinate changes on \(\mathrm{GL}_{md}(K_p)\) and \(\mathrm{GL}_m(D)\)
that commute with the corresponding restriction embeddings. The upper change
applies \(\psi\) entrywise. The lower change applies \(\phi\) entrywise and then
conjugates by a change-of-basis matrix. The lower change preserves and reflects
regular semisimplicity. If tests on \(F\) and \(E\) match for the pushforward
measures, their pullbacks satisfy weighted transfer matching for the original
measures. The character is pulled back on units through \(\phi\), and the
transfer factor uses the tensor automorphism and the inverse image under
\(\psi\) of the normalizing scalar.

The proof transports the tensor basis through the two field isomorphisms and
checks the restriction square entrywise in this basis. Conjugation accounts for
the remaining basis change. It preserves the determinant character, and the
basis invariance of the transfer factor identifies the two matching relations
under conjugation. The result then follows from
`cyclicInductionMatchingTransport` and `cyclicInductionMatchingRingEquiv`.

This is a coordinate form of the local matching of Henniart and Herb,
*Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)* (1995),
§§3.1–3.3 and 3.6. It applies at a place with the completed tensor product
identified with the given extension, as in their globalization in §8.
