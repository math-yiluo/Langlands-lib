# Strong constituent relations across group isomorphisms

The module `Langlands.Covering.KazhdanPatterson.OrderOneConstituentTransport`
compares the strong constituent relations `IsIrreducibleSocle` and
`IsIrreducibleHead` of `Langlands.Classification` on two sides of a group
isomorphism. `IsIrreducibleSocle ρ π` says that `π` is irreducible, that there is
an injective intertwining map `j` from `π` into `ρ`, and that every injective
intertwining map from an irreducible representation into `ρ` has the image of
`j`. `IsIrreducibleHead ρ π` says that `π` is irreducible, that there is a
surjective intertwining map `q` from `ρ` onto `π`, and that every surjective
intertwining map from `ρ` onto an irreducible representation has the kernel of
`q`.

## Declarations

- `Langlands.Classification.isIrreducibleSocle_comp_groupEquiv_iff e` and
  `Langlands.Classification.isIrreducibleHead_comp_groupEquiv_iff e`: for a
  multiplicative equivalence `e : H ≃* G` and representations `ρ`, `π` of `G`,
  the relation holds for the pullbacks `ρ ∘ e`, `π ∘ e` exactly when it holds for
  `ρ`, `π`.
- `Langlands.KazhdanPatterson.orderOneConstituents_iff`: for genuine
  representations `P`, `X` of the degree-one cover of `GL_r(F)` and an
  isomorphism `j` from the projection transport of `P` to an ordinary smooth
  representation `Y`, `X` is the irreducible socle (respectively head) of `P`
  exactly when the transport of `X` is the irreducible socle (respectively head)
  of `Y`.

## Proofs

Pullback along `e` keeps each underlying linear map, so an embedding or quotient
map for `ρ`, `π` is one for the pullbacks, with the same image or kernel.
Irreducibility is preserved by `CuspidalSupport.isIrreducible_comp_mulEquiv_iff`.
A competing irreducible subrepresentation or quotient of the pullback is pulled
back along the inverse equivalence and compared using the uniqueness clause of
the original relation. Pullback along the inverse gives the reverse implication,
because the two composed actions are the original ones. This is the two-group
form of the same-group argument of the module
`Langlands.Representation.Classification.ConstituentAutomorphismTransport`.

The projection transport `orderOneToLinear` is the pullback along the inverse of
the topological group isomorphism `orderOneCoverEquiv`. So
`orderOneConstituents_iff` composes the pullback comparison with
`isIrreducibleSocle_iff_of_equiv` and `isIrreducibleHead_iff_of_equiv` for the
equivalence underlying `j`.

## Source

The relations are those used by Zelevinsky, *Induced representations of
reductive p-adic groups II*, §§3.1 and 9.1 (pp. 180 and 197), for `⟨Δ⟩` and
`⟨Δ⟩ᵗ`, and by Kaplan, Lapid and Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, §7.1 (p. 1082), for their covered analogues. The
retained PDFs are `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`, and
`kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
