# Principal coset descent from chamber incidence

`PacketTable.GLComparison.principalIncidenceOver` proves normalized coset
descent for the rows restricted by `ofRowsOver F`. It assumes an involutive
twist, second countability of the connected ordinary group, replete ambient
rows and `ChambersOver F`. The deformation parameter and the transfer
factors use the same nonarchimedean local field \(F\), which can differ
from the coefficient field \(E\) of the general linear tests.

## From chambers to class covers

First enlarge the restricted Levi loci by small central shifts. This lets
the comparison use Levi points that become regular in the ambient group
after translation. The proof uses [`centralFamily`](LocalPrincipalFamilyProof.md)
for the translated rows and
[`Bifactor.leviBifactor`](../SimultaneousTransfer/LeviBifactorProof.md)
to compare transfer factors under restriction to the Levi subgroup.

Apply [`ChambersOver.scalar`](LocalPrincipalIncidenceLists.md) to these
enlarged loci. At each sufficiently large depth, choose the incidence
witness for each ambient row. An absent label means that all chambers are
missed, so the lists are empty. For a chosen Weyl label \(b\),
[the chamber comparison](LocalPrincipalIncidenceCover.md)
produces one Levi row and bijections on the source and target classes.
Translation, restriction and the change of ambient representatives give
\[
  \Delta_{\rm amb}(\iota y)=\chi(b)^n\Delta_{\rm Levi}(y).
\]
The same list and source map work at every point where a coset comparison
is required. The comparison uses `Descent.chamber` for both the twisted
and ordinary charts.

## Normalization and specialization

`ScalarClasses.transport` uses [`Descent.strictOrbit`](LocalPrincipalStrictProof.md)
on each side to
match the orbits meeting the tests and compare their centralizer measures
and level volumes. [`principalTransport`](LocalPrincipalTransportProof.md)
gives the normalized coset identities from this transport.
[`principalShifts`](LocalPrincipalShiftsProof.md) returns to the original
restricted rows because the small shifts may be chosen in the two
preimage levels of the coset tests.

`principalIncidence` proves `PrincipalIncidenceStatement` by using the
specified topology, valuative relation and local field structure on
`E.Carrier`. At this field the two chamber predicates and the two
restricted row constructions agree by definition, as in
[`AubertBaseField`](AubertBaseField.md). The argument assumes incidence
and deformation on the rays and does not construct them for a given
packet system.
