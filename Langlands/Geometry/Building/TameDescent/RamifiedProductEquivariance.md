# Product comparison and tame scalar extension: the per-building facts

This module collects the facts about one building datum that compare its
specified product comparison (the Moy–Prasad isomorphism of Kaletha–Prasad,
Theorem 13.5.1) with the one of a base change along a tamely ramified
extension. The module `TameDescent.RamifiedProductEquivarianceDescent`
combines them into the equivariance of the product comparison.

Throughout, `L/F` is a finite extension of non-archimedean local fields inside
a separable closure `Ω` of `F`, `K → K'` are the maximal unramified fields of
`F` and `L`, `H` is a group scheme over `K`, `ιP : H(K) → H(K')` is scalar
extension of points (`rationalExtend`) and `ιV : Lie(H) → Lie(H_{K'})` is
scalar extension of tangent vectors (`GenericLie.baseChangeMap`).

## Statements over an arbitrary field

- `BuildingData.IsMoyPrasadProductHom.surjective_and_eq_one_iff`: given the
  existence statement `UnramifiedMoyPrasadProductExistenceStatement`, a
  specified product comparison `φ` of `B` at `x` and depths `(r, s)` is
  surjective, and `φ g = 1` exactly when `g` lies in the depth-`s` subgroup
  `G(K)ᵐᶜ_{x,s}`.
- `BuildingData.exists_isMoyPrasadProductHom`: given the same existence
  statement, a specified product comparison exists.
- `BuildingData.IsMoyPrasadProductHom.commutes_of_congruenceRange`: given
  `UnramifiedMoyPrasadProductCongruenceRangeStatement`, an automorphism `θ` of
  `H` that maps `x` to `x'` commutes with the specified product comparisons of
  `B` at `x` and of `B'` at `x'` when `(r, s)` lies in the range
  `MoyPrasadCongruenceRange r s`.

Each of these is a direct instance of the cited statement at the given data.
They are stated separately so that later proofs apply them over the field
`L`, where they are used with `F := L` and `H := H_{K'}`.

## Differential and scalar extension

`baseChangeMap_genericLie_map` states that for an endomorphism `f` of `H`,
`ιV (Lie f X) = Lie (f_{K'}) (ιV X)`, where `f_{K'}` is the base change of
`f` to `K'`. It is the identity `Lie.kernelFieldExtension_target` read
through the additive wrappers of `GenericLie`.

## The square of product comparisons

`BuildingData.baseChange_productHom_commutes_of_comparison` assumes:

- `K'/K` is finite Galois, `L/F` has ramification index `e > 0`, and
  `algebraMap K K'` is the map of maximal unramified fields induced by an
  isomorphism `j` of separable closures over `L`;
- `R` is a base change of `B` to `K'`, and the centralizer tori of `B` and
  `R` are weakly induced;
- `E` is a finite Galois splitting field of the centralizer torus of `B`
  with `[K' : K]` prime to `[E : K]`;
- `D` is an induced power factorization of that torus whose induced torus
  stays induced over `K'`;
- every nonzero root filtration of `B` at `x` and depth `r` is the preimage
  under `ιP` of the filtration of the pulled back character of `R` at `y` and
  depth `e·r`;
- `0 < r ≤ s ≤ 2r`, `0 < n ≤ m ≤ 2n`, `n ≤ e·r` and `m ≤ e·s`;
- `φ` and `ψ` are the specified product comparisons of `B` at `x` and depths
  `(r, s)`, and of `R` at `y` and depths `(n, m)`.

Its conclusion has two parts. First, `ιP` carries `G(K)ᵐᶜ_{x,r}` into
`G(K')ᵐᶜ_{y,n}` and `ιV` carries `Lie(𝒢_{x,r})` into `Lie(𝒢_{y,n})`. Second,
the square `(ιP, ιV)` from `φ` to `ψ` commutes (`MoyPrasadHom.Commutes`).

The proof assembles results of the modules `TameDescent.RamifiedBaseChangeForward`
and `TameDescent.RamifiedProductBaseChangeSquares`:

- `BuildingData.baseChange_forward`, at depths `r` and `s`, gives the
  inclusions of groups and Lie lattices;
- `rationalExtend_mem_filtration_of_comparison` gives the inclusions of root
  subgroup filtrations;
- `comap_minimalCongruentPoints_mulDepth_of_coprime` (module
  `TameDescent.RamifiedTorusReflection`) with `minimalCongruentPoints_antitone`
  gives the inclusion of the torus filtrations;
- `torusLieExtend_mem_minimalCongruentLie` gives the inclusion of the torus
  Lie lattices;
- `BuildingData.baseChange_torusHom_commutes` gives the torus square.

`BuildingData.baseChange_productHom_commutes` then gives the square of
product comparisons.

## Kernel reflection

`BuildingData.productHom_eq_one_of_baseChange` keeps the hypotheses above,
except the factorization `D` and the inequalities `n ≤ e·r` and `m ≤ e·s`,
and adds the following:

- the existence statement `UnramifiedMoyPrasadProductExistenceStatement`.
  Through `surjective_and_eq_one_iff`, it identifies the kernel of the
  specified product comparison over `F` with the depth-`s` subgroup, and
  the kernel over `L` with the depth-`m` subgroup;
- `y` is fixed by every `σ ∈ Gal(K'/K)` acting on root functions;
- `[K' : K]` is a unit in the valuation ring of `L`;
- the depth-`m/e` subgroup of `B` at `x` equals the depth-`s` subgroup.

Under these hypotheses, let `h` be in `G(K)ᵐᶜ_{x,r}` and `h₁` in
`G(K')ᵐᶜ_{y,n}` with `h₁ = ιP h`. If `ψ h₁ = 1`, then `φ h = 1`.

Proof: `surjective_and_eq_one_iff` over `L` puts `h₁` in `G(K')ᵐᶜ_{y,m}`.
The group reflection `BuildingData.comap_minimalCongruentMoyPrasad_mulDepth_le`
(module `TameDescent.RamifiedBaseChangeReflection`), at depth `m/e`, then
puts `h` in `G(K)ᵐᶜ_{x,m/e}`. By the window hypothesis this is `G(K)ᵐᶜ_{x,s}`,
and `surjective_and_eq_one_iff` over `F` gives `φ h = 1`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1
(printed pp. 474–476) constructs the comparison over the maximal unramified
extension as a product of the torus and root-block comparisons, and states
its equivariance under automorphisms in alternative (1). The printed argument
invokes functoriality and the conjugacy of maximal split tori, and then
descends unramifiedly. That argument does not verify that the conjugating
depth-zero parahoric acts equivariantly on the comparison for a fixed torus.
The route through a tamely ramified base change and kernel reflection is not
the book's. The
registered source is `kaletha-prasad-2023-bruhat-tits-new-approach` with
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
