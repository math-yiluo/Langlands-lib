# The reducibility exponent of the smooth dual

Over a nonarchimedean local field, take a locally split cover family with
coefficients in the \(n\)-th roots of unity and \(n\cdot 1_F\ne 0\).
`IsKPReducibilityExponent.contragredient` preserves the positive exponent
in the test of Kaplan, Lapid, and Zou, Proposition 6.10(2), when the base
is admissible and irreducible. The test uses a supplied block comparison
and an ambient central character. Dualizing its normalized induction sends
a test at `s` for the smooth dual to a test at `-s` for the base. The coefficient
character in this second test is identified by involutivity of inversion.
Admissible biduality identifies the first block with the base and the second
block with its twist at `-s`. The test inductions are admissible, so
irreducibility is equivalent under smooth duality. The two possible signs of
the exponent then give the same criterion.

`kpCover_compactOpenCofinal` supplies the compact open subgroups used in
admissible biduality from the local splitting of the extension.

[Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group*](https://doi.org/10.1090/ert/659)
