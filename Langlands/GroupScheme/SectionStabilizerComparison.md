# Pulling a stabilizer back from a section

Write \(I\) for the group of stabilizers of a \(G\)-action on \(Z\),
\(\chi:Z\to C\) for an invariant map and \(\epsilon\) for its section.
Put \(J=\epsilon^* I\). For \(i:R\to Z\), the group over \(R\) obtained
by pulling \(J\) back along \(\chi i\) has the canonical identification
`sectionFibreIso` with the stabilizer at \(\epsilon\chi i\).
`IsSectionTransport` requires that, under this identification, an
isomorphism to \(i^* I\) be induced on every test by conjugation by
every element taking \(\epsilon\chi i\) to \(i\).

`SectionStabilizerComparisonStatement` assumes that \(G\) and \(Z\) are
separated over the base and that \(i\) is smooth. The orbit of \(\epsilon\)
must factor through a smooth surjective quasi-compact map \(G\times C\to R\).
Assume also that \(J\) becomes commutative after a quasi-compact
schematically dominant base change. Then \(J\) and \(i^* I\) are smooth
commutative group schemes, and there is a unique isomorphism
\((\chi i)^* J\simeq i^* I\) satisfying `IsSectionTransport`.

This abstracts the comparison on the regular locus in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.1, Lemma 2.1.1, pp. 29–30.
There \(i\) is an open immersion and the section is the Kostant section.
The statement takes the orbit properties and commutativity after base
change as inputs. Its conclusion concerns \(R\) and leaves extension
across the complement of the regular locus separate.
