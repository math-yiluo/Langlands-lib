# Uniqueness of the ordered factorization of `G(K)_{x,r}` modulo `G(K)_{x,s}`

Module `Langlands.Geometry.Building.KPUnramifiedMoyPrasadOrderedFactorsProof`,
namespaces `Langlands.Geometry.Building` and
`Langlands.Geometry.Building.MaximalUnramified.BuildingData`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `H` an affine group over `K`
with building data `B : MaximalUnramified.BuildingData F H`, `S` its maximal split torus,
`j : Z → H` the inclusion of the centralizer `Z = Z_H(S)` (`B.centralizer.j`), and
`U_a(K) = rootGroupPoints B.i a` the points of the root group of a relative root `a`. For a
cocharacter `ν` of `S`, `aneg : Fin nneg → relativeRoots B.i` and
`apos : Fin npos → relativeRoots B.i` are enumerations of the indivisible relative roots
positive on `-ν` and on `ν` (`RelativeRoot.indivisiblePositiveRoots`). The index map
`TorusRootModelFamilyData.orderedIntegralIndex aneg apos` on `Fin (nneg + (npos + 1))` lists
the roots `aneg j`, then the torus index `none`, then the roots `apos j`.

When `Z` is a torus (`hT : IsTorus B.centralizer.Z`), `G(K)ᵐᶜ_{x,t}` is
`B.minimalCongruentMoyPrasad hT x t`, and the depth-`t` factor sets
`B.minimalCongruentFactorSet hT x t` (module `KPMinimalCongruentMoyPrasadProduct`) are the
image `j(Z(K)ᵐᶜ_t)` of the minimal congruent filtration for the index `none` and the block
`U_{a,x,t} U_{2a,x,t}` (`filtrationBlock`) for the index `some a`.

## Statements

- `unramifiedMoyPrasadOrderedFactors : UnramifiedMoyPrasadOrderedFactorsStatement` proves the
  statement of the module `KPUnramifiedMoyPrasadQuotientStatements`: the uniqueness part of
  Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition 7.3.12 (5)
  (printed p. 250) over `K = F^ur`, for the constant concave functions `r` and `s`. Let `Z` be
  a torus, `x` a point of the apartment, `0 < r ≤ s`, `ν` a generic cocharacter, and `aneg`,
  `apos` injective. For every family `p` on `Fin (nneg + (npos + 1))` whose members lie in the
  depth-`r` factor sets of their indices, the ordered product `(List.ofFn p).prod` lies in
  `G(K)ᵐᶜ_{x,s}` if and only if every `p j` lies in the depth-`s` factor set of its index.

The three other declarations do not assume that `Z` is a torus, nor that `ν` is generic, and
involve no depth:

- `orderedRootGroupProduct_mem_rootGroupSpan`: for an enumeration `a` of the indivisible roots
  positive on `ν`, an ordered product of points `u j ∈ U_{a j}(K)` lies in the span
  `B.rootGroupSpan (positiveRelativeRoots B.i ν)` of the root groups of the `ν`-positive roots.
- `eq_of_orderedRootGroupProduct_eq`: for an injective such enumeration, two families `u`, `v`
  with `u j, v j ∈ U_{a j}(K)` and equal ordered products are equal.
- `eq_of_orderedCellProduct_eq`: for injective enumerations `aneg`, `apos`, let `p`, `q` be
  families on `Fin (nneg + (npos + 1))` whose members at the indices of `aneg j` lie in
  `U_{aneg j}(K)`, whose member at the torus index lies in the image of `Z(K)` under `j`, and
  whose members at the indices of `apos j` lie in `U_{apos j}(K)`. If their ordered products
  are equal, then `p = q`.

## Implemented proof

*Root products.* Every indivisible root positive on `ν` is a `ν`-positive root, so each
`U_{a j}(K)` lies in the span, and so does a product of their elements
(`orderedRootGroupProduct_mem_rootGroupSpan`). The ordered multiplication of the root groups of
the indivisible positive roots is injective on rational points
(`RelativeRoot.orderedRootSubgroupPoints_injective_of_statement`, module
`ChamberOrderedInjective`, applied to the proof `RelativeRoot.dynamicRootOrderedProduct` of
`DynamicRootOrderedProductStatement`, module `DynamicRootOrderedProductProof`); this is
`eq_of_orderedRootGroupProduct_eq`.

*The open cell.* The ordered product of a family on `Fin (nneg + (npos + 1))` is the product of
the ordered product of its members at the indices of `aneg`, of its member at the torus index,
and of the ordered product of its members at the indices of `apos`
(`OrderedFixerFactorizationProof.list_prod_ofFn_eq`). For `p` and `q` as in
`eq_of_orderedCellProduct_eq`, the equality of the ordered products therefore reads
`u · j(z) · v = u' · j(z') · v'` with `u`, `u'` in the span of the root groups of the roots
positive on `-ν`, `z, z' ∈ Z(K)`, and `v`, `v'` in the span of the root groups of the roots
positive on `ν`. By the uniqueness of such factorizations (`eq_of_mul_eq_mul`, module
`KPLocalMoyPrasadIntersectionCell`), `u = u'`, `z = z'` and `v = v'`. Applying
`eq_of_orderedRootGroupProduct_eq` to `u = u'` with the cocharacter `-ν` and to `v = v'` with
`ν` gives the equality of the members at the root indices, and `z = z'` that of the members at
the torus index.

*The statement.* If every `p j` lies in the depth-`s` factor set, it lies in `G(K)ᵐᶜ_{x,s}`
(`minimalCongruentFactorSet_subset`, module `MinimalCongruentCell`), and so does the ordered
product. Conversely, let the ordered product `g` of `p` lie in `G(K)ᵐᶜ_{x,s}`. Since `s > 0`,
`minimalCongruentMoyPrasad_exists_orderedFactors` (module `KPMinimalCongruentMoyPrasadProduct`)
gives a family `q` with members in the depth-`s` factor sets and ordered product `g`. The
factor sets decrease with the depth (`minimalCongruentFactorSet_antitone`), so the members of
`q` lie in the depth-`r` factor sets, as those of `p` do. A member of a depth-`r` factor set
is a point of `U_a(K)` for a root index `some a`
(`filtrationBlock_subset_rootGroupPoints`, module `MoyPrasadOrderedEmbedding`: the block
`U_{a,x,r} U_{2a,x,r}` lies in `U_a(K)`, which contains `U_{2a}(K)`), and lies in the image of
`j` for the torus index. So `eq_of_orderedCellProduct_eq` applies to `q` and `p`, and `q = p`:
every `p j` lies in the depth-`s` factor set.

The proof uses the hypothesis `0 < r` only through `0 < s`, and compares the two
factorizations in `U⁻(K) · Z(K) · U⁺(K)` rather than in `G(K)ᵐᶜ_{x,r}`; the root factors are
the blocks `U_{a,x,t} U_{2a,x,t}`, as in the statement. Kaletha–Prasad obtain the injectivity
in Proposition 7.3.12 (5) from their Proposition 2.11.3 (2) (end of the proof, printed
p. 251); the proof here uses the two uniqueness results of the Library named above instead.
