# Root coordinates and product Moy–Prasad comparisons under scalar extension

## Setting

The notation is that of the module `TameDescent/RamifiedProductBaseChange`.
For a field extension \(k\to K\), building data \(B\) for an affine group
\(H\) over \((k,v)\) with maximal split torus \(i\colon S\to H\), and
`R : B.BaseChange w`, the building data `R.buildingData` over \((K,w)\) lives
on the literal base change \(i_K\colon S_K\to H_K\) with the base-changed
centralizer datum. As there, \(a\mapsto a_K\), \(g\mapsto g_K\) and
\(X\mapsto X_K\) are the pullback of characters, scalar extension of
rational points (`rationalExtend`) and scalar extension of tangent vectors
(`GenericLie.baseChangeMap`). A character \(a\) has no higher roots
(`HasNoHigherRoots i a`) if no \(n a\) with \(n\ge 2\) is a root. The root
vector coordinate `rootVectorLie` (module `UnramifiedRootBlockCoordinates`)
identifies the root group \(U_a(k)\) (`rootGroupPoints i a`) with the
weight space \(\mathfrak g_a\) and is \(0\) off \(U_a(k)\); a block vector
coordinate (`IsBlockVectorLie i a R θ`, same module) is a map
\(\theta\colon H(k)\to\operatorname{Lie}(H)\) that is additive on
\(U_a(k)\), vanishes exactly on \(U_{2a}(k)\) there, and sends
\(g\in U_a(k)\) to a vector of \(\mathfrak g_a\) satisfying the commutator
condition for \(g\) modulo \(U_{2a}\).

## Main statement

`Langlands.Geometry.Building.BaseChangeRootCoordinatesStatement`: for fields
\(k\to K\) in universe `u`, valuations \(v\) of \(k\) and \(w\) of \(K\) with
values in \(\mathbb Z\cup\{0\}\), an affine group \(H\) over \(k\), building
data \(B\) for \(H\) over \((k,v)\) and `R : B.BaseChange w`, the following
three statements hold.

1. For every indivisible root \(a\) of \(B\), \(a_K\) is an indivisible root
   of `R.buildingData`.
2. Let \(R_0\to k\) and \(R_0'\to K\) be rings and let \(H\) and \(H_K\) be
   smooth. Let \(a\neq 0\) be a character of \(S\) without higher roots for
   \(B\) and \(a'\neq 0\) a character of \(S_K\) without higher roots for
   `R.buildingData`, with \(a'=a_K\). Then for every \(g\in U_a(k)\) the
   scalar extension of the root vector coordinate of \(g\) for \(a\) (with
   coefficients \(R_0\)) is the root vector coordinate of \(g_K\) for \(a'\)
   (with coefficients \(R_0'\)).
3. Let \(R_0\to k\) and \(R_0'\to K\) be rings and let \(H\) be smooth. Let
   \(a\neq 0\) be a character of \(S\) such that \(2a\) has no higher roots
   for \(B\), \(\theta\) a block vector coordinate of \(B\) at \(a\) and
   \(\theta'\) a block vector coordinate of `R.buildingData` at \(a_K\).
   Then \(\theta(g)_K=\theta'(g_K)\) for every \(g\in U_a(k)\).

The theorem `baseChangeRootCoordinates` proves the statement for every
universe `u`.

## Further declarations

The module also proves that the specified product comparisons of building
data over the maximal unramified extension of a local field \(F\) and of
its base change to that of a second local field \(L\) commute with scalar
extension, given
the depth inclusions and the torus square as hypotheses. These are section
theorems; the module does not state them as propositions.

- `IntegerValuationBuildingData.BaseChange.two_smul_baseChange`: the
  pullback of \(2a\) is twice the pullback of \(a\).

Let \(F\) and \(L\) be non-archimedean local fields with maximal unramified
extensions \(K\), \(K'\) and valuation rings \(O\), \(O'\)
(`inertiaFixedField`, `fixedFieldIntegers`), with any algebra structure
\(K\to K'\). Let \(B\) be building data for \(H\) over \(K\)
(`MaximalUnramified.BuildingData`) with torus centralizer (`hT`), let
`R : IntegerValuationBuildingData.BaseChange (valuation L) B` be such that
the centralizer of `R.buildingData` is a torus (`hC`), and let \(x\), \(y\)
be apartment points of \(B\) and `R.buildingData`. For an indivisible root
\(a\) of \(B\) write \(a_{K'}\) for `baseChangeRoot R a`. In namespace
`Langlands.Geometry.Building.MaximalUnramified.BuildingData`:

- `two_smul_baseChangeRoot_val`: \(2a_{K'}=(2a)_{K'}\).
- `baseChangeMap_mem_moyPrasadRootBlockLie`: if \(X\mapsto X_{K'}\) maps the
  depth-\(s\) Lie lattice at \(x\) (`moyPrasadDepthLie`) into the
  depth-\(m\) Lie lattice at \(y\), it maps the depth-\(s\) root block
  lattice of \(a\) (`moyPrasadRootBlockLie`, the depth-\(s\) Lie lattice
  intersected with the root space of \(a\)) into that of \(a_{K'}\) at
  depth \(m\).
- `rationalExtend_mem_filtration_two_smul`: if \(g\mapsto g_{K'}\) maps the
  depth-\(r\) filtration of every root \(c\) at \(x\) into the depth-\(n\)
  filtration of \(c_{K'}\) at \(y\) (hypothesis `hF`), it maps the
  depth-\(r\) filtration of \(2a\) into the depth-\(n\) filtration of
  \(2a_{K'}\), when \(2a\) is a root.
- `baseChangeMap_moyPrasadDoubleVectorLie`: for \(g\in U_{2a}(K)\), the
  scalar extension of the doubled-root vector coordinate
  (`moyPrasadDoubleVectorLie`, the root vector coordinate for \(2a\)) of
  \(g\) is the doubled-root vector coordinate of \(g_{K'}\) for \(a_{K'}\).
- `baseChange_rootHom_commutes_of_nonmultipliable`: if \(2a\) is not a root
  and \(X\mapsto X_{K'}\) maps the depth-\(s\) root block lattice of \(a\)
  into the depth-\(m\) one of \(a_{K'}\), every specified root-block
  comparison (`IsMoyPrasadRootHom`) for \(a\) at \((r,s)\) and every one for
  \(a_{K'}\) at \((n,m)\) commute with \((g\mapsto g_{K'},X\mapsto X_{K'})\)
  (`MoyPrasadHom.Commutes`).
- `baseChange_rootHom_commutes_of_multipliable`: the same when \(2a\) is a
  root, for \(r\le s\le 2r\) and \(n\le m\le 2n\), if moreover
  \(g\mapsto g_{K'}\) maps the depth-\(r\) filtrations of \(a\) and \(2a\)
  into the depth-\(n\) ones of \(a_{K'}\) and \(2a_{K'}\).
- `baseChange_rootHom_commutes`: both cases together, under `hF` and the
  depth-\(s\)/depth-\(m\) Lie lattice inclusion.
- `rationalExtend_mem_rootBlockSubgroup`: under `hF`, \(g\mapsto g_{K'}\)
  maps the root block \(U_{a,x,r}\) into \(U_{a_{K'},y,n}\).
- `rationalExtend_centralizer_j`: scalar extension of points commutes with
  the inclusion of the centralizer and its base change.
- `baseChange_productHom_commutes`: let \(0<r\le s\le 2r\),
  \(0<n\le m\le 2n\), let the centralizer tori \(T\) of \(B\) and \(T'\) of
  `R.buildingData` be weakly induced over \(F\) and \(L\), and let
  \(\varphi\) at \((r,s)\) for \(B,x\) and \(\psi\) at \((n,m)\) for
  `R.buildingData`, \(y\) be specified product comparisons
  (`IsMoyPrasadProductHom`). Assume that \(g\mapsto g_{K'}\) maps the depth
  group \(J_{x,r}\) (`minimalCongruentMoyPrasad`) into \(J_{y,n}\), that
  \(X\mapsto X_{K'}\) maps the depth-\(r\) and depth-\(s\) Lie lattices into
  the depth-\(n\) and depth-\(m\) ones, `hF`, that scalar extension maps the
  depth-\(r\) points and Lie lattice of \(T\) (`minimalCongruentPoints`,
  `minimalCongruentLie`) into the depth-\(n\) ones of \(T'\), and that the
  weakly induced torus comparisons (`moyPrasadWeaklyInducedTorusHom`) of
  \(T\) at \((r,s)\) and \(T'\) at \((n,m)\) commute with scalar extension
  of points and tangent vectors of \(T\). Then \(\varphi\) and \(\psi\)
  commute with \((g\mapsto g_{K'},X\mapsto X_{K'})\) on representatives
  (`MoyPrasadHom.Commutes`).
- `baseChange_torusHom_commutes`: let \(L\subseteq F^{\mathrm{sep}}\) be a
  finite extension carrying a compatible local-field structure with
  ramification index \(e>0\), with an isomorphism
  \(j\colon F^{\mathrm{sep}}\to L^{\mathrm{sep}}\) over \(L\) such that the
  algebra map \(K\to K'\) is the one induced by \(j\)
  (`inertiaFixedFieldMap F L j`). For \(0<r\le s\le 2r\),
  \(0<n\le m\le 2n\) with \(m\le e s\), weakly induced centralizer tori as
  above, and a `WeaklyInducedFactorization` \(D\) of \(T\) whose induced
  torus has affine underlying scheme and stays induced, with affine
  underlying scheme, after base change to \(K'\), the weakly induced torus
  comparisons of \(T\) and \(T'\) commute with scalar extension. This
  supplies the torus hypothesis of `baseChange_productHom_commutes`.

## Proofs

*Main statement.* The three clauses are
`IntegerValuationBuildingData.BaseChange.baseChange_mem_indivisibleRoots`,
`IntegerValuationBuildingData.BaseChange.rootVectorLie_eq` and
`IntegerValuationBuildingData.BaseChange.blockVectorLie_eq` (module
`TameDescent/RamifiedProductBaseChange`) for the given data.

*Root squares.* For a nonmultipliable root, the Library's
`moyPrasadRootHom_commutes_of_nonmultipliable` (module
`RootVectorLieFieldExtension`) applies with \(C=\) `R.buildingData`,
\(P=\) `rationalExtend`, \(d=\) `GenericLie.baseChangeMap` and
\(a'=a_{K'}\): its coordinate hypothesis is `rootVectorLie_eq`, and
\(2a_{K'}\) is not a root by `two_smul_baseChangeRoot_mem_iff`. For a
multipliable root, `moyPrasadRootHom_commutes_of_multipliable` (module
`RootBlockVectorFieldExtension`) applies in the same way: its block
coordinate hypothesis is `blockVectorLie_eq`, its doubled-root hypothesis is
`baseChangeMap_moyPrasadDoubleVectorLie` (which is `rootVectorLie_eq` for
\(2a\), with \(2a\) and \(2a_{K'}\) nonzero and without higher roots), and
its filtration hypotheses come from `hF` and
`rationalExtend_mem_filtration_two_smul`. The root block lattice inclusion
comes from the Lie lattice inclusion and `baseChangeMap_mem_rootLieSpace`.

*Product square.* `baseChange_productHom_commutes` is the Library's
`productHom_commutes_of_factors` (module `TameDescent/RamifiedProductAssembly`)
with \(C=\) `R.buildingData`, \(P=\) `rationalExtend`,
\(d=\) `GenericLie.baseChangeMap`, torus maps given by scalar extension of
points and tangent vectors of \(T\), and \(\sigma=\) `baseChangeRoot R`.
The centralizer compatibilities are `rationalExtend_centralizer_j` and
`GenericLie.baseChangeMap_map`; the root squares are
`baseChange_rootHom_commutes`, the root block inclusions
`rationalExtend_mem_rootBlockSubgroup`, and the root block lattice inclusions
`baseChangeMap_mem_moyPrasadRootBlockLie` at depth \(r\).

*Torus square.* `baseChange_torusHom_commutes` is the Library's
`moyPrasadWeaklyInducedTorusHom_commutes_torusExtend` (module
`TameDescent/RamifiedTorusMoyPrasad`) for the centralizer torus, whose base
change is the centralizer torus of `R.buildingData`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): the proof of
Theorem 13.5.1 (§13.5) assembles the product comparison of Moy–Prasad
quotients over the maximal unramified extension from the torus comparison
and the comparisons for indivisible root blocks, and then descends it along
the maximal unramified extension by Galois fixed points; Proposition 12.9.4
identifies concave filtration subgroups and their integral models with
fixed points under a tame Galois group; Proposition B.6.9 treats tame scalar
extension for the weakly induced torus. The statements here, which compare
root coordinates and product comparisons of building data and of its
literal base change to a ramified extension, are not in the book. The
coordinate clauses are `BaseChange.baseChange_mem_indivisibleRoots`,
`BaseChange.rootVectorLie_eq` and `BaseChange.blockVectorLie_eq`, and the
product square is `productHom_commutes_of_factors` (module
`TameDescent/RamifiedProductAssembly`) applied with the root squares
`moyPrasadRootHom_commutes_of_nonmultipliable` and
`moyPrasadRootHom_commutes_of_multipliable` and the torus square
`moyPrasadWeaklyInducedTorusHom_commutes_torusExtend`.
