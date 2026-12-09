# Bernstein–Lapid continuation for compact-finite KP Borel sections

## Declarations

- `Langlands.KazhdanPatterson.kpCoverEisensteinInstance_of_cover` proves that
  `CoverEisensteinTheoremStatement.{u, u}` (Bernstein–Lapid, Theorem 2.3, for finite central
  covers and compact-finite automorphic inducing data) implies
  `KPCoverEisensteinInstanceStatement.{u}`, its instance for the Kazhdan–Patterson cover of
  the general linear group, the standard Borel and compact-finite inducing sections.
- `Langlands.KazhdanPatterson.KPCoverEisensteinInstanceReductionStatement` is this
  implication as a proposition:
  `CoverEisensteinTheoremStatement.{u, u} → KPCoverEisensteinInstanceStatement.{u}`.
- `Langlands.KazhdanPatterson.kpCoverEisensteinInstanceReduction` proves it.

This file proves the implication and neither of its two statements.

## Proof

The standard Borel data of the general linear group give the specialization of Bernstein and Lapid, *On the meromorphic continuation of Eisenstein series*, Theorem 2.3, to compact-finite Kazhdan–Patterson inducing sections. The adelic central projection, rational splitting and canonically lifted unipotent radical satisfy the covering hypotheses. The inducing section is automorphic on the quotient by the lifted radical and rational Levi.

The diagonal chart identifies the convergence comparisons for the Eisenstein series and normalized intertwiner. Local Fréchet continuation is transported in this chart, and the finite meromorphic expansion of the intertwiner is expressed in compact-finite sections with the Weyl-conjugate character.

The scheme functional equation first gives the equation for expansions
with compact-finite target sections. For an expansion in arbitrary smooth
target sections, the coefficient space is projected onto the preimage
of the compact-finite sections. The section-valued intertwiner lies in
that subspace on the common regular chamber, because it agrees there
with the scheme expansion. Scalar meromorphic uniqueness preserves the
represented intertwiner on the common holomorphy domain after projection.
Linearity of the Eisenstein series on the regular chamber and the same
uniqueness theorem identify the corresponding target Eisenstein families.

Each Borel root form in the diagonal chart is a nonzero constant times the
difference of the two coordinates of that root. Scaling the local clearing
product therefore transfers the scheme singularity bound to the KP
hyperplanes for both operations.

## Sources

The four conclusions are those of Bernstein–Lapid, Theorem 2.3 (1), (3),
(4) and (6), with the Fréchet form of the Corollary of §8.6. For the
cover, the flat families and the intertwining integral see
Kazhdan–Patterson, *Metaplectic forms*, §II.1, pp. 107–111.
