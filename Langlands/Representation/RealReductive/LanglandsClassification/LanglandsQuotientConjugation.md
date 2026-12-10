# Transport of Langlands quotients under compact conjugation

`LanglandsQuotientConjugationStatement` says that a fixed irreducible
\((\mathfrak g_{\mathbb C},K)\)-module is a Langlands quotient for one
set of data if and only if it is a Langlands quotient for any compact
conjugate of those data. Here `IsLanglandsQuotient` requires a
surjective intertwiner out of the Harish-Chandra module of normalized
induction.

The transport follows from the induced picture in Knapp,
*Representation Theory of Semisimple Groups* (1986), Chapter VII, §1,
and from the description of the Harish-Chandra module as the smooth
\(K\)-finite vectors in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups* (2nd ed., 2000),
§§0.2.4–0.2.6. `inductionConjugation` supplies the continuous equivalence
of the induced representations.

In the proof, a continuous intertwiner carries the span of each compact
orbit to the span of the image orbit. Applying it to limits of
one-parameter difference quotients shows that it preserves smooth
vectors and commutes with the real Lie action. Complex linear extension
gives compatibility with the complexified Lie action. The intertwiner
and its inverse therefore restrict to the Harish-Chandra spaces.
Precomposing a quotient map with the appropriate restriction transports
the quotient, preserving surjectivity.
