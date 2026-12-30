# Localization of a signed unitary group at a nonsplit place

`Langlands.Global.UnitaryMatrixModel.finitePointsHomeomorph` identifies
the p-adic group `QuasiSplitUnitary.points P Q b n` with the points of
the global signed unitary scheme over a completion of the number
field. The comparison uses a specified presentation of the quadratic
extension at the place. It carries the three subgroups of
`QuasiSplitUnitary.standardParabolic P Q b c` to the images of the
corresponding scheme maps for every set of cuts `c`.

## The presentation

Take fields `L/K` and `E/F` with respective bases `β` and `B` indexed
by `Fin 2` and automorphisms `σ` and `τ` over their base fields. For
embeddings `φ : K → F` and `j : L → E`, `IsFieldPresentation` requires
that `j` restrict to `φ` on the base, that `j (β k) = B k` for both
indices and that `j ∘ σ = τ ∘ j`. The unitary application uses the
nonidentity automorphisms.

Expanding `x` in `β` shows that the coordinates of `j x` in `B` are
the images under `φ` of the coordinates of `x`. Apply this fact to
`x * β k` to transport the columns of the matrix of left multiplication
by `x`. Taking matrix traces transports the field trace. Compatibility
with the automorphisms then transports every entry of `traceGram`.
The lemmas `gram_map` and `basisScalars_map` apply these computations to
the signed Gram matrix and the two scalar matrices defining the scheme.

## Topology and points over the completion

Suppose `F` and `E` are topological rings, `E` has the module topology
over `F` and `E/F` is separable. The block realization is continuous
by linearity for the module topologies on matrices. Its inverse on
the commutant uses `unrealize`, which evaluates each block on the
coordinates of `1` and sums the results against the basis. This is
continuous entry by entry. Applying both arguments to a matrix and
its inverse gives `matrixHomeomorph` on the groups of units restricted
to the respective isometry subgroups.

Let `K` be a number field, `i` a place and `eF` a bicontinuous ring
isomorphism from `F` to `placeCompletion K i`. Use `baseMap i eF`,
the natural embedding into the completion followed by `eF.symm`, for
`φ`. Given the field presentation, `pointsHomeomorph` realizes
`g ∈ QuasiSplitUnitary.groupOf τ d` in blocks, maps entries by `eF`,
and uses the inverse of `HermitianIsometry.affinePointsHomeomorph`.
The transported defining matrices give the subgroup membership
equivalence required by this composition. The resulting map is a
topological group isomorphism to
`PlaceGroupPoints K (groupScheme β σ d) i`.

For `d = SplitBC.size b n`, the range tests for the three scheme maps
reduce to block conditions in the general linear group. Transport
through `eF` and the block realization gives the parabolic, Levi and
unipotent conditions for the original matrix over `E`.

## Finite places

At `i = .inr v` take p-adic fields `P,Q` with `Q/P` quadratic, a scalar
tower over the p-adic ground field and a bicontinuous identification
of `P` with the completion. The presentation uses
`QuasiSplitUnitary.conjugation P Q` for `τ`. The module topology
comes from `PadicField.padicTowerModuleTopology`, so the preceding
comparison specializes to `finitePointsHomeomorph`. Its three
`finitePointsHomeomorph_mem_*_iff` lemmas use the maps into the
ambient group, composing the Levi and unipotent maps with the
parabolic inclusion.

This construction assumes the presentation. It does not establish
its existence or treat a completion where the quadratic algebra splits.
