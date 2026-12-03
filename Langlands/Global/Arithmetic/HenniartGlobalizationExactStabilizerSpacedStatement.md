# Relative globalization from the spaced exact-stabilizer proposition

`Langlands.Global.HenniartGlobalizationExactStabilizerSpacedStatement`
changes the Harris premise of `HenniartGlobalizationExactStabilizerStatement`
to `Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}`.
The latter applies over CM bases whose maximal totally real subfield has even
degree over the rationals. It requires the exact Weil stabilizer at the
auxiliary place and archimedean weights at distance at least two. The conclusion
is `RelativeGaloisGlobalization.{uK, uQ, uW, uP}`. For each arithmetic
fundamental-class family, p-adic field `K` and homomorphism `q` from its
absolute Galois group to a finite group, it gives a finite Galois extension
of number fields and a distinguished place of the base whose completion is
isomorphic to `K`. The Weil image there covers every unitary virtual class
whose irreducible constituents factor through `q`. The equality after
completion transport holds in the exact Grothendieck group of continuous
representations of the Weil group of `K`.

`HenniartGlobalizationExactStabilizerSpacedReductionStatement` has the five
local premises of `HenniartGlobalizationExactStabilizerReductionStatement`.
They concern normalized reciprocity, restriction of induced representations,
associated central characters, supercuspidal induction and local transfer
reciprocity. Its conclusion is the preceding implication.

`HenniartGlobalizationExactStabilizerSpacedTCReductionStatement` gives the
variant of `henniartGlobalizationExactStabilizerTC_of_inputs` with spaced
versions of both the character-realization premise and Proposition 4.8.
Supercuspidal induction is required over totally complex bases. The
conclusion `RelativeGaloisGlobalizationTC` supplies a totally complex
base for use in subsequent pole comparisons.

These are relative forms of Henniart (2000), Théorème 3.1 and §§3.3–3.7.
The stabilizer condition is Harris (1998), §4, equation (4.12).
The real quadratic field in Henniart (2001), §5.1, gives the even real
degree. Henniart's §5.5 uses regular infinitesimal character and §5.7(ii)
requires distinct weights above each base embedding. The gap of at least
two gives the regular highest weight used in the Library's
`Harris1998Theorem12CuspidalMultiplicityStatement`.
