# Semisimple fibres and equisingular geometric distributions over the reals

## The distribution spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.3, p. 475, defines \(D_{\mathrm{géom}}(\mathcal O,\omega)\)
using support over a semisimple conjugacy class \(\mathcal O\), then takes
the span over the \(\tilde G\)-equisingular classes.

Take a real `MW.LeviSpace` with inclusion \(j:M\to G\), origin \(z\),
and restricted automorphism \(\beta\). The twisted inclusion in the two
charts is \(x\mapsto j(x)z\). For the real class of \(s\), `realClassFibre`
is the set of \(u t\) with \(t\) semisimple in that class, \(u\) unipotent
and \(u^{-1}t\beta(u)=t\). This uses the multiplicative Jordan relation.
Semisimplicity is `TwistedSemisimple` and unipotence means that the matrix
minus the identity is nilpotent in every finite-dimensional algebraic
representation, as in `Stabilization.Geometric.Component.Unipotent`.

`sameNeutralCentralizer` expresses \(M_x=G_{j(x)z}\) via an isomorphism of
the identity components of the two full centralizer models commuting with
the inclusions into \(G\). `realEquisingular` imposes this condition at
every point of the semisimple real class. `realGeomAt` takes geometric
distributions supported on the corresponding fibre. `realEquisingularGeom`
is the sum of these submodules over all equisingular semisimple classes.
It concerns a single real component.

The compact quotient and orbital evaluations are those of `realArchOrbital`.
They use the real source integrals in the chosen Haar coordinates, with
the full stabilizer, character \(\omega\) and no discriminant factor.
`Transfer.Archimedean.OrbitalStatement` from the Endoscopy programme
provides convergence. Equality of two such evaluations at a given index
is unchanged by a common nonzero scalar normalization.

## Comparison on an invariant neighborhood

`RealEquisingularSeparationStatement` isolates a sufficient condition
for comparing the local test functions of V.1.3, p. 475, and V.1.11,
pp. 489–490, especially the step following (1)–(4) on p. 490.
For two classes \(f,g\) in the compact invariant quotient,
`realGermAgreement` requires a smooth real function \(q\) invariant under
twisted conjugation and zero on the semisimple fibre such that
\[
   I^M(p,\omega,f)=I^M(p,\omega,g)
   \quad\text{for every regular index }p\text{ with }|q(p)|<\epsilon
\]
for some \(\epsilon>0\). The regular indices are `SimultaneousTransfer.Regular`,
with commutative centralizer and torus identity component.

Then the pairings of \(f,g\) with every member of `realGeomAt` agree.
The equisingular span lies in `realGeom`. If the condition holds for
each equisingular class, with \(q,\epsilon\) allowed to vary, the pairings
agree on that span. This comparison uses a neighborhood of the indicated
invariant form. It does not assert that arbitrary local representatives
of weighted integrals exist or satisfy this condition.
