# Descent by the neutral torsion centralizers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1,
p. 147, allows a change inside the regular stable class before the
unramified centralizer test of §5.4, pp. 151–152. This module gives a
conditional case split which searches the full set of geometric conjugates
satisfying the same twisted rationality equation. In particular, failure of
the test for a single representative does not suffice for vanishing.

## The geometric test

For a compact decomposition $Q$ of $\gamma$ and a regular diagram fibre,
`DiagramJordan.RamifiedClass` requires that for every rational conjugate
there exists a neutral centralizer of the conjugated prime-to-$p$ part
which fails `Centralizer.HasModel`. The latter requires both quasi-splitness
and an integral model with reductive group. `DiagramJordan.Coordinates`
asks for a torsion position and adjoint coordinates on the geometric image
of each neutral centralizer passing the test.

`DiagramJordan.alternatives` first tests whether any rational conjugate
has a centralizer passing this test. In the affirmative case the unipotent
factor belongs to the neutral centralizer by `Centralizer.neutral`.
The coordinates, Weyl and Lang input, and diagram hypotheses give an
integral representative for the conjugate. `DiagramJordan.combine` composes
the two changes and retains the original rational matching locus. Otherwise
`exists_centralizer` constructs an actual centralizer for each conjugate,
and the failed existence test rules out its having the required model.
Both arguments use the group bound on the endoscopic group $H$.
The disjunction suffices and no exclusivity assertion is needed.

## From diagrams to the Lie inputs

`DiagramArgument.Centralizers` records the two group bounds separately,
a pinning, a fixed regular direction, a regular fibre and the coordinate
input. The remaining hypotheses concern auxiliary central lifts off compact
support, ramified cover presentations in the case of `RamifiedClass`, and
compact cover data for an integral representative with an unramified diagram.
The structure does not ask for a chosen compact decomposition or integral
representative. `RegularDiagramFibre.toral` reads the endoscopic torus
coordinate directly from the chosen lift.

`cases_of_centralizer` uses compactness and the central projections to
exclude noncompact arguments. For a compact argument the Jordan input
applies by commutativity of the regular centralizer. In the ramified branch
removal supplies the torsion diagrams for the original rows. In the integral
branch the bound on $G$ and the fixed direction permit use of the unramified
diagram input at the new torsion point. Its Galois equation follows by
removing the fixed unipotent part. The corresponding compact cover still
refers to the original row index.

`cases_of_centralizer_laurent` applies the standard and paired Laurent Lie
inputs to the local models in the compact cover, with the stated residue
characteristic, rank, facet independence, closed orbit and measure hypotheses.
Ramified support gives cancellation without either Lie input. This reduction
does not construct the cover presentations or prove the diagram and Lie inputs.
