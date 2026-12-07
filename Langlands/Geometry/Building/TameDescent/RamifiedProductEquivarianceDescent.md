# Equivariance of the product comparison by tame base change

This module proves that an automorphism `θ` of `H` commutes with the
specified product comparisons of two building data over `K`. The product
comparison is the Moy–Prasad isomorphism of Kaletha–Prasad, Theorem 13.5.1.
The proof passes to a tamely ramified base change of ramification index `e`.
There it compares with product comparisons at supplied depths `(n, m)` in the
congruence range, with `n ≤ e·r` and `m ≤ e·s`. It then descends the
commutation through a kernel reflection.

## Setting

- `L/F` is a finite extension of non-archimedean local fields inside a
  separable closure `Ω` of `F`, with ramification index `e > 0`.
- `K → K'` are the maximal unramified fields of `F` and `L`. The extension
  `K'/K` is finite Galois, and `algebraMap K K'` is the map induced by an
  isomorphism `j` of separable closures over `L`.
- `[K' : K]` is a unit in the valuation ring of `L`, and is prime to the
  degrees of finite Galois splitting fields `E`, `E'` of the centralizer tori
  of building data `B`, `B'` of `H` over `K`.
- `R`, `R'` are base changes of `B`, `B'` to `K'`. All four centralizer tori
  are weakly induced.
- `D`, `D'` are induced power factorizations of the centralizer tori of `B`,
  `B'` whose induced tori stay induced over `K'`.
- `x`, `x'`, `y`, `y'` are points of the apartments of `B`, `B'`, `R`, `R'`.
  Every nonzero root filtration of `B` at `x` (of `B'` at `x'`) and depth `r`
  is the preimage under `H(K) → H(K')` of the filtration of the pulled back
  character at `y` (at `y'`) and depth `e·r`.
- `y'` is fixed by `Gal(K'/K)`, and the base change of `θ` maps `y` to `y'`
  (`AutomorphismMapsPoint`).
- The depths satisfy `0 < r ≤ s ≤ 2r` and `0 < n ≤ m ≤ 2n`. The pair
  `(n, m)` is in `MoyPrasadCongruenceRange`, with `n ≤ e·r` and `m ≤ e·s`.
- The depth-`m/e` subgroup of `B'` at `x'` equals its depth-`s` subgroup.

Under these hypotheses, `θ` commutes with the specified product comparisons
`φ` of `B` at `x` and `φ'` of `B'` at `x'` at depths `(r, s)`. This is
`BuildingData.productHom_commutes_of_tameBaseChange`. That theorem takes the
existence statement `UnramifiedMoyPrasadProductExistenceStatement` and the
congruence range statement `UnramifiedMoyPrasadProductCongruenceRangeStatement`
as hypotheses.

## Proof

The steps use the lemmas of `TameDescent.RamifiedProductEquivariance`:

1. `exists_isMoyPrasadProductHom` over `L` gives specified product
   comparisons `ψ` of `R` at `y` and `ψ'` of `R'` at `y'`, at depths `(n, m)`.
2. `baseChange_productHom_commutes_of_comparison` for `(B, R)` and for
   `(B', R')` gives two facts. Scalar extension carries the depth-`r` groups
   and Lie lattices into the depth-`n` ones. The squares from `φ` to `ψ` and
   from `φ'` to `ψ'` commute.
3. `productHom_eq_one_of_baseChange` for `(B', R')` gives the kernel
   reflection. If `ψ'` kills the extension of `h`, then `φ'` kills `h`.
4. `IsMoyPrasadProductHom.commutes_of_congruenceRange` over `L` gives the
   upstairs square from `ψ` to `ψ'` for the base change of `θ`. This uses the
   congruence range hypothesis on `(n, m)`.
5. `rationalExtend_map` and `baseChangeMap_genericLie_map` say that scalar
   extension intertwines `θ` with its base change, on points and on tangent
   vectors.
6. `surjective_and_eq_one_iff` over `F` gives surjectivity of `φ'`.
7. `MoyPrasadHom.Commutes.of_lifted_square_of_kernel` (module
   `TameDescent.ComparisonKernelDescent`) combines these facts into the
   commutation of the square `(θ, Lie θ)` from `φ` to `φ'`.

## Closed statement

`RamifiedProductEquivarianceStatement` states the theorem for every field
`F`, extension `L`, group scheme `H` and data as above, in universe `u`. It
keeps all the base-change and depth hypotheses listed under Setting,
including `MoyPrasadCongruenceRange n m`, the bounds `n ≤ e·r` and
`m ≤ e·s`, and the equality of the depth-`m/e` and depth-`s` subgroups of
`B'` at `x'`. It does not assume the general statements
`UnramifiedMoyPrasadProductExistenceStatement` and
`UnramifiedMoyPrasadProductCongruenceRangeStatement`; its proof supplies
them.

`ramifiedProductEquivariance` proves the statement. The existence statement
is the first component of `moyPrasadProductExistence`, applied to
`unramifiedMoyPrasadOrderedFactors`, `unramifiedMoyPrasadRestrictionAssembly`,
`unramifiedMoyPrasadLieGrading` and `unramifiedMoyPrasadRootComparison`. The
congruence range statement is `unramifiedMoyPrasadProductCongruenceRange`.

Elaborating the definition abstracts its nested instance proofs into
auxiliary lemmas. The statement's hypotheses therefore agree with the binder
types of `productHom_commutes_of_tameBaseChange` only up to proof
irrelevance inside reducible definitions. The proof assigns the application
of that theorem to the goal directly, and the kernel type checks it.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1
(printed pp. 474–476) constructs the comparison over the maximal unramified
extension as a product of the torus and root-block comparisons, and states
its equivariance under automorphisms in alternative (1). The printed argument
invokes functoriality and the conjugacy of maximal split tori, and then
descends unramifiedly. That argument does not verify that the conjugating
depth-zero parahoric acts equivariantly on the comparison for a fixed torus.
The route here is not the book's. It base changes along a tamely ramified
extension of degree prime to the splitting degrees. Upstairs it uses
supplied nonnegative real depths `(n, m)` satisfying
`MoyPrasadCongruenceRange n m`, with `n ≤ e·r` and `m ≤ e·s`, where equivariance is `unramifiedMoyPrasadProductCongruenceRange`.
It then descends through the group reflection of the module
`TameDescent.RamifiedBaseChangeReflection` at depth `m/e`, which uses the
supplied equality of the depth-`m/e` and depth-`s` subgroups of `B'` at
`x'`.
The registered source is `kaletha-prasad-2023-bruhat-tits-new-approach` with
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
