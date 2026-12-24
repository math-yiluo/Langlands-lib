# The transporter for a torus centralizer

`TorusTransporterStatement` compares the two realizations of Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), §§6.1–3, pp. 381–382.
The strongly regular class is `Elliptic.RegularDatum.HasFirstClass`. The
class for general connected reductive centralizers is `SemisimpleDatum.HasClass`.
This comparison concerns the cohomology classes before duality evaluation.

For a torus $T$, the diagonal centre in $T(\overline F\otimes_F\mathbb A_F)$
is the entire diagonal copy of $T(\overline F)$. `TorusTransporter.toCentreH1`
is induced by the identity on these geometric adelic points. The statement
asserts that this map is bijective.

In the strongly regular elliptic data the reference centralizer is the
chosen maximal torus. Its preimage in the simply connected cover of the
derived group maps into the derived group by the covering map. The assertion
`RepresentsPreimage` says that this map represents the derived centralizer.
Using that representation, `TorusTransporter.datum` keeps the reference
point and the given geometric isomorphism. The statement identifies the two
class predicates for every adelic point of the specified geometric class.
