# Candidate existence from spaced Harris induction

`Langlands.Henniart.CandidateExistenceExactStabilizerSpacedReductionStatement`
changes the first premise of `CandidateExistenceExactStabilizerReductionStatement`
to `Global.Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}`.
This permits the use of Harris induction on CM bases of even real degree for
inducing characters whose archimedean weights above each base embedding are
at distance at least two. The auxiliary character satisfies Harris's exact
stabilizer condition (4.12). The four further premises are associated
supercuspidal induction, local relative class formation, certified pole
comparisons, and the properties of the composite map.

`CandidateExistenceExactStabilizerSpacedTCReductionWithLocalClassFormationStatement` makes the same
change to `CandidateExistenceExactStabilizerTCReductionStatement`. Its
supercuspidal induction, pole comparison and composite-map premises concern
totally complex bases. It retains `LocalRelativeClassFormationStatement.{0}`
as an explicit premise. Both reductions conclude
`CandidateExistenceStatement.{uK, uW, 0, uE, uQ}` with the same five
independent universe parameters as the corresponding original reductions.
For each p-adic field `K` and homomorphism `q` from its absolute Galois
group to a finite group, the five premises give a candidate whose domain
contains every unitary virtual Weil class whose irreducible constituents
factor through `q`.

Henniart (2000), Théorème 3.1 and §§3.7–3.8, supplies the construction
over the p-adic fields of §1.1. The certified comparisons express the
pairing argument in Lemme 2.8, pp. 447–448, using the pole orders at
`s = 0`. The first premise applies Harris (1998), Proposition 4.8, to
spaced data over the common CM base.
Henniart (2001), §5.1, supplies the real quadratic subfield construction.
Spacing gives the regular highest weight used in the Library's formulation
of the multiplicity input from §5.5.
