# From the regular sums to distributions with finite orbital support

`Unramified.InducedExtensionStatement` states a conditional form of the
passage in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.4.4–8, pp. 303–309. It keeps the induced family and
both normalizations of `InducedRegular` throughout. For the scalar
formulation see also Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §§2.4, 2.7–8, 3.3–5, pp. 124, 126–128, 137–139.

## Classes and shifts

`InducedClasses` places the ordinary and stable regular evaluations over
class spaces $Y$ and $C$. A diagram for a pair of indices forces their
classes to correspond under $d:C\to Y$. Each side is presented by an
`OrbitalSpace`, including the action, character, quotient of test functions
and finite number of rational orbits per fiber. `Germs` asks for ordinary
expansions compatible with the auxiliary lifts and vanishing of the
positive terms at each equisingular class. Equisingularity uses the
geometric centralizers of the given representatives. These hypotheses
model the local step of II.2.1–3, pp. 259–263 and II.4.5, pp. 304–305.

There are two regular loci. The ambient locus is dense and carries the
scalar identity. Only the full Levi matching is used for translation.
`toClassData` records the restriction and keeps the same transfer on
tests. `InducedShifts` specifies the translations on indices, their
factors, the actions on points and diagrams, and the monomial map $D$
relating the tori. On the ordinary side conjugation gives the factor
$\omega(g)$. On the stable side translation has factor one. The data
also include a bound on the absolute roots in `RestrictedCharacters`,
the geometric central torus action, ordinary weighted descent covering
finite orbital support and the shifted auxiliary lift data.

`InducedTransportStatement` asks for matching on classes, small root
coordinates, the logarithmic pullback conditions, translation of the
full rows near one and the geometric shifts. The residue characteristic
is explicitly greater than five. The exponential bound in each datum
and the restricted character hypotheses are separate from this condition.
The geometric action gives access to the weight and representative
conditions in `CentralTorusShifts`.

## Distribution identity

`InducedIdentityStatement` assumes equality of the two scalar sums for
all ambient-regular rows of the family. For every member with the above
class, germ and shift data and every stable distribution $\delta$ whose
pullback to test functions is supported on finitely many orbits, it asks
for finite orbital support of ${}^tT\delta$ and
$$
 r^{\mathcal E}(\delta)=r({}^tT\delta).
$$
Here $T$ is the original test transfer. The left side sums the stable
values of `distributionTower` over the induced elliptic lifts with
`D.coefficient`. The right side evaluates the ordinary form of the same
datum. The support formulation uses I.5.1, pp. 119–120 and I.5.4,
pp. 129–130. `OrbitalSupportStatement` relates it to the local duals in
`SemisimpleExtensionStatement` and bounds their dimensions.

The intended scope is that of II.4.1, p. 300, with I.6.1, p. 157,
I.6.3, pp. 159–160 and the Haar conventions of I.2.4, pp. 34–35.
Applying the implication there requires constructing these presentations
for the unramified data, verifying the root bounds, geometric actions,
local expansions, descent and auxiliary hypotheses, and supplying the
regular identity. This file states the implication and does not prove
those inputs or the implication itself.
