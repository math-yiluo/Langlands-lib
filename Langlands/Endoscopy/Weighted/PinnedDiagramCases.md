# Rational diagram cases at the original pinned row

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1,
p. 147, excludes noncompact arguments, and §5.4, pp. 151–152,
uses the absence of a torsion diagram or a change of representative
to obtain an integral diagram in the unramified case. The following
results concern the matching side of these alternatives.

For a pinned Levi with its field and `ReferenceRoots`, `rootCorrection`
applies the pinned origin theorem and the center comparison from root
norms. Fix a geometric target with a correction, a regular row satisfying
`GeometricTarget.Row`, and a reference pinning. The row hypotheses
identify the geometric equation with the original locus and tests
and describe the neutral subgroups. `frames` uses the fixed regular
direction supplied by the pinning.

`rowPoint` realizes each rational diagram point in the original row.
If the row is nonempty, one geometric pair gives an indexed test, so
the target supplies a regular fibre. `rowEquiv` then uses the
[diagram equivalence](DiagramLocusEquiv.md) and the equality of the
geometric and original loci. For an empty row the forward map already
forces the domain to be empty. `rowEquiv_conjugate` compares rational
Levi conjugacy in both directions and `row_representatives` transports
the original labels to rational diagram points.

* `noncompact_diagram` realizes each diagram point in the geometric
  locus and applies the pinned noncompact exclusion. Every ambient
  conjugate misses the twisted unit, each row integral is zero and the
  transferred sum vanishes.
* `no_torsion_diagram` uses removal of the commuting topologically
  unipotent factor in a Jordan decomposition. Emptiness at the torsion
  point forces emptiness of the rational, geometric and original loci.
  The labels are empty, the coefficient is zero and the transferred
  sum vanishes.
* `compact_diagram` takes `TorsionCoordinatesStatement` and the root
  norm hypothesis. In the nonempty case both group bounds follow from
  the ambient bound. The coordinate theorem applies to the connected
  fixed subgroup for conjugation by the torsion factor when it has
  the required model. The pinned compact alternatives then give a
  Jordan decomposition and a nonempty torsion diagram locus. Either
  every rational representative fails the unramified centralizer test
  in `RamifiedClass`, or `PositionedDiagram` retains the integral
  representative, an unramified diagram there and an ambient centralizer
  base constructed by the Levi realization theorem. No vanishing claim
  in the ramified case is made here.
