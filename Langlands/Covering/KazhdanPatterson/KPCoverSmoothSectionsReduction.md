# Smooth Bernstein–Lapid continuation for KP Borel sections

## Declarations

- `Langlands.KazhdanPatterson.kpCoverSmoothSections_of_torus` proves that
  `KPCoverEisensteinInstanceStatement.{u}` (the compact-finite Kazhdan–Patterson instance)
  and `KPCoverSmoothTorusStatement.{u}` (module `KPCoverSmoothTorus`: the split torus parts
  `CoverSmoothTorusFor` of Bernstein–Lapid, Theorem 2.3, for all smooth inducing sections, at
  the Kazhdan–Patterson cover) together imply `KPCoverSmoothSectionsStatement.{u}`, the
  instance for the Kazhdan–Patterson cover of the general linear group, the standard Borel and
  all smooth inducing sections.
- `Langlands.KazhdanPatterson.KPCoverSmoothSectionsTorusReductionStatement` is this
  implication as a proposition: `KPCoverEisensteinInstanceStatement.{u} →
  KPCoverSmoothTorusStatement.{u} → KPCoverSmoothSectionsStatement.{u}`.
  `Langlands.KazhdanPatterson.kpCoverSmoothSectionsTorusReduction` proves it.
- `Langlands.KazhdanPatterson.kpCoverSmoothSections_of_cover` proves the same conclusion from
  `KPCoverEisensteinInstanceStatement.{u}` and `CoverSmoothEisensteinTheoremStatement.{u, u}`
  (Bernstein–Lapid, Theorem 2.3, for all finite central covers and all smooth inducing
  sections), through `kpCoverSmoothTorus_of_cover`.
- `Langlands.KazhdanPatterson.KPCoverSmoothSectionsReductionStatement` is this second
  implication as a proposition: `KPCoverEisensteinInstanceStatement.{u} →
  CoverSmoothEisensteinTheoremStatement.{u, u} → KPCoverSmoothSectionsStatement.{u}`.
  `Langlands.KazhdanPatterson.kpCoverSmoothSectionsReduction` proves it.

This file proves the two implications and none of the four statements they connect.

## Proof

The proof uses only the split torus parts of the smooth theorem, at the
Kazhdan–Patterson cover and its standard Borel, for every closed matrix
representation. For the standard Borel of the split general linear group, the rational
power-center subgroup is a maximal abelian subgroup of the torus preimage.
Its extended inducing character agrees with the KP character on the
power-center preimage, is trivial on the lifted rational diagonal and is
faithful on the covering kernel. The scheme-induced smooth torus sections
then agree with the KP sections. The parameter equivalence transfers
meromorphy and the chamber agreement from the scheme Eisenstein series.

The character extension is continuous if a section has a nonzero value.
Conjugation by the lifted permutation transports the extension and the
inducing law to the target section space. The scheme intertwining operator
agrees in the regular chamber with the flat KP intertwining operator, with
the output Iwasawa height divided out. The same parameter equivalence
conjugates the two Weyl actions. Thus the continuations in the functional
equation give values in the three scheme continuation sets at the
corresponding parameters.

`KPCoverSmoothTorusStatement` supplies one scalar holomorphy domain for all
sections of the given inducing character. Different closed matrix
representations can give different scalar representatives and Fréchet
realizations. The scalar identity theorem identifies the representatives
on their common holomorphy domain. Restricting the local Fréchet
realizations to that domain gives the required realization for each
representation, with the originally chosen scalar continuation.

The compact-finite KP instance gives the Eisenstein root-hyperplane bound
for compact-finite sections. For the other sections the root forms in the
scheme bounds are nonzero multiples of differences of KP coordinates.
The zero section is handled by the identically zero family and meromorphic
uniqueness. This also covers inducing data for which the entire space of
sections is zero.

## Sources

The model for the four conclusions is Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3 (1), (3), (4) and (6) and
the Corollary of §8.6. For the KP section spaces and the Borel operations
see Kazhdan–Patterson, *Metaplectic forms*, §II.1, pp. 107–111.
