# Regrouping the regular geometric expansion

`RegularGeometricRegroupingStatement` starts from a geometric expansion
whose finite test has regular support at an auxiliary place. It assumes
rational lifts of the stable and ordinary adelic indices, compatible
geometric measures normalized from a regular reference in each stable
class, and constancy of the relative Hasse multiplicity in that class.
The weighted adelic terms have finite support and their sum equals the
original geometric side.

`regularGeometricRegrouping` first discards the nonregular rational
terms. For each regular representative it uses independence of the
admissible measures to replace its term by the term with transported
reference Haar. The equality `regularGeometricAdelicTerm` then gives
the common orbital term for its ordinary adelic index.

A nonzero normalized term gives a point of the orbit where the test is
nonzero. Transporting that witness along ordinary adelic conjugation
shows that the coverage property of `GeometricSide` supplies a
representative for every rational conjugacy class in the fibre.
Distinctness makes the correspondence bijective.
`regularAdelicLiftMultiplicity` gives the cardinality of this fibre,
which equals the relative Hasse multiplicity of the reference by
hypothesis. Thus the image of the finite set of regular representatives
contains the support of the weighted adelic sum. Summing over the
fibres of that finite map gives the equality.

This is the regrouping step from the rational to the adelic orbital
expansion in Kottwitz, *Points on some Shimura varieties over finite
fields*, J. Amer. Math. Soc. **5** (1992), equations (19.2)–(19.5),
pp. 441–442.
