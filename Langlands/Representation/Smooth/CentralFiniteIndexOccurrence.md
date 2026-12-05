# Irreducible subrepresentations and quotients for groups finite over their centre

Module `Langlands.Representation.Smooth.CentralFiniteIndexOccurrence`,
namespace `Langlands.CentralFiniteIndex`. Let \(G\) be a group whose centre
\(Z\) has finite index, and let \(\sigma\) be an irreducible complex
representation of \(G\) on which every \(z \in Z\) acts by a scalar
\(\chi(z)\). The module proves that, for an admissible representation
\(\rho\) of a suitable topological group \(G\), the representation
\(\sigma\) is a subrepresentation of \(\rho\) exactly when there is a nonzero
intertwiner \(\rho \to \sigma\). Both conditions are thereby equivalent to
\(\sigma\) being a quotient of \(\rho\).

## Declarations

### Scalar central action (abstract group, `Finite (G ⧸ Subgroup.center G)`)

- `centralIntertwiningMap χ hρ hσ f`: if the centre acts on \(\rho\) and
  \(\sigma\) through the same scalars \(\chi\), every linear map
  \(f\) commutes with the centre and is recorded as an intertwiner of the
  restrictions to \(Z\).
- `exists_injective_of_surjective_of_central`: in that situation, every
  surjective intertwiner \(q : \rho \to \sigma\) has an injective
  intertwiner \(\sigma \to \rho\). Choose a linear section \(s\) of \(q\);
  it commutes with \(Z\), and `FiniteQuotientAveraging.intertwinerAverage`
  (module `Langlands.Representation.FiniteQuotientProjection`) averages
  \(g \mapsto \rho(g)\, s\, \sigma(g)^{-1}\) over \(G/Z\). Each term is
  still a section of \(q\), so the average \(f\) satisfies \(q f = 1\) and
  is injective.
- `exists_surjective_of_central`: if the centre acts on \(\rho\) through
  scalars, every surjection from a subrepresentation \(S \subseteq \rho\)
  onto \(\sigma\) extends to a surjection \(\rho \to \sigma\). A linear
  retraction \(\rho \to S\) is averaged by
  `FiniteQuotientAveraging.intertwinerAverage`; it stays a retraction of the
  inclusion by `intertwinerAverage_leftInverse`, and the surjection is
  composed with it.

### Finite-dimensional representations

- `isFiniteLength_of_finiteDimensional`: a finite-dimensional complex
  representation has finite length as a module over the group algebra
  `MonoidAlgebra ℂ G` (it is Noetherian and Artinian over \(\mathbb C\)).
- `exists_injective_of_surjective`: for finite-dimensional \(\rho\) and
  \(\sigma\) as above, an irreducible quotient \(\sigma\) of \(\rho\) is a
  subrepresentation of \(\rho\). The Library reduction
  `Langlands.exists_injective_of_scalarCentralSubs`
  (`Langlands.Representation.ScalarSubReduction`) reduces, by induction on
  length, to subrepresentations on which the whole centre acts by
  \(\chi\); there `exists_injective_of_surjective_of_central` applies.
- `exists_surjective_of_injective`: dually, an irreducible
  subrepresentation \(\sigma\) of a finite-dimensional \(\rho\) is a
  quotient of \(\rho\), by `Langlands.quotientOfScalarCentralQuotients`
  (`Langlands.Representation.ScalarQuotientReduction`) combined with
  `exists_surjective_of_central`.

### Averaging over a compact open central subgroup (topological group)

- `centralFixedSubrepresentation ρ K hK`: for a subgroup \(K \le Z\), the
  \(K\)-fixed vectors of \(\rho\) form a subrepresentation, because \(K\)
  commutes with \(G\).
- `averageMap_apply_of_le_center`: for a smooth \(\rho\) and a compact open
  subgroup \(K \le Z\), the averaging operator `Compact.averageMap`
  (module `Langlands.Representation.Compact.Definitions`) commutes with every
  \(\rho(g)\).
- `centralAverage` and `centralAverage_surjective`: this averaging operator
  as a surjective intertwiner from \(\rho\) onto
  `centralFixedSubrepresentation ρ K`. Surjectivity uses
  `Compact.averageMap_id`: averaging fixes \(K\)-fixed vectors.

### The equivalence

- `exists_ne_zero_of_isIrreducible`: an irreducible representation has a
  nonzero vector.
- `exists_injective_iff_exists_ne_zero`: let \(G\) be a topological group
  whose centre has finite index and in which every open subgroup contains
  a compact open subgroup contained in the centre. Let \(\rho\) be
  admissible (`IsAdmissible`: smooth, with finite-dimensional fixed vectors
  for every open subgroup) and \(\sigma\) irreducible with central scalars
  \(\chi\). Then there is an injective intertwiner \(\sigma \to \rho\) if
  and only if there is a nonzero intertwiner \(\rho \to \sigma\).
- `exists_compact_central_openSubgroup_le`: in a locally compact Hausdorff
  nonarchimedean group whose centre has finite index, every open subgroup
  \(H\) contains a compact open subgroup contained in the centre. The centre
  is closed (it is the centralizer of the whole group), hence open, having
  finite index; a nonarchimedean group has an open subgroup inside any
  neighbourhood of the identity, here inside \(C \cap H \cap Z\) for a
  compact neighbourhood \(C\), and an open subgroup is closed, so it is
  compact.
- `isSubrepresentation_iff_exists_ne_zero`: the same equivalence for
  smooth representations `SmoothRep.{0, uG, uV} ℂ G` of a locally compact
  Hausdorff nonarchimedean group whose centre has finite index:
  `τ.IsSubrepresentation J ↔ ∃ f : J ⟶ τ, f ≠ 0` for admissible \(J\) and
  irreducible \(\tau\) on which the centre acts through scalars.

## Proof of the equivalence

Fix a nonzero vector \(w_0\) of \(\sigma\).

- Suppose \(\iota : \sigma \to \rho\) is injective. Smoothness of \(\rho\)
  gives an open subgroup \(H\) fixing \(\iota(w_0)\); choose a compact open
  \(K \le H\) inside the centre. Since \(\iota\) is injective, \(K\) fixes
  \(w_0\), so \(\chi\) is trivial on \(K\), and therefore \(K\) fixes all of
  \(\iota(\sigma)\). Thus \(\iota\) lands in the subrepresentation \(S\) of
  \(K\)-fixed vectors, which is finite-dimensional by admissibility. By
  `exists_surjective_of_injective` there is a surjection \(S \to \sigma\);
  composed with `centralAverage` it is a surjection \(\rho \to \sigma\),
  in particular nonzero.
- Suppose \(f : \rho \to \sigma\) is nonzero, say \(f(v) \ne 0\). Choose an
  open \(H\) fixing \(v\) and a compact open \(K \le H\) inside the centre.
  The restriction of \(f\) to the finite-dimensional subrepresentation \(S\)
  of \(K\)-fixed vectors is nonzero at \(v\), hence surjective because
  \(\sigma\) is irreducible. By `exists_injective_of_surjective`, \(\sigma\)
  embeds in \(S\), and so in \(\rho\).

## Provenance

This is derived infrastructure. It combines two standard averaging
arguments: averaging over the finite group \(G/Z\), as in Maschke's
theorem, which applies to linear maps commuting with \(Z\) because \(Z\)
acts on both sides through the same scalars; and averaging over a compact
open central subgroup, which projects an admissible representation
equivariantly onto a finite-dimensional subrepresentation. The reduction
from a central character to exact scalar central action is the length
induction of `Langlands.exists_injective_of_scalarCentralSubs` and
`Langlands.quotientOfScalarCentralQuotients`. In particular no form of the
Stone–von Neumann theorem is used. The module is used to compare the
subrepresentation and quotient forms of Kazhdan–Patterson, *Metaplectic
forms* (1984), Lemma I.2.7, for the covered torus of a metaplectic cover of
\(\mathrm{GL}_r\), whose centre has finite index.
