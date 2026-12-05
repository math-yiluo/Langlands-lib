# Root-block coordinates of the specified root comparisons

Let `F` be a nonarchimedean local field with maximal unramified extension
`K` and ring of integers `O` of `K`, let `B` be unramified building data
for a group `H` over `K`, and let `a` be an indivisible relative root. Write
`U_{a,x,t}` for the root filtration subgroup at `x` and `U_{2a,x,t}` for its
doubled-root factor (trivial when `2a` is not a relative root). Write
`θ₂` for the root vector coordinate at `2a` (`rootVectorLie` at `2a`).

The module `KPMoyPrasadGaloisRoots` assumes a representative formula for
the specified root comparisons. For every factorization `g = v w` with
`v ∈ U_{a,x,r}` and `w ∈ U_{2a,x,r}`, the sum `θ(v) + θW(w)` must lie in the
root block lattice and represent the comparison at `g`. Here `θ` is a block
vector coordinate and `θW(w)` has the unmodified torus commutator property
at `2a`. This module derives that formula from the value formulas of the
specified root comparisons proved in the modules
`KPMoyPrasadRootComparisonProof` and `KPMoyPrasadAdditiveRootComparison`:

- for a multipliable root, `moyPrasadRootHom_apply_of_multipliable`: a
  formula through some block vector coordinate `θV` and `θ₂`, which assumes
  the lattice membership;
- for a nonmultipliable root, `moyPrasadRootHom_apply_of_nonmultipliable`:
  a formula through the root vector coordinate at `a`.

## Coordinates

- `IsBlockVectorLie.apply_eq`: two block vector coordinates at `a` agree on
  the root group of `a` when `2a` has no higher multiples among the roots.
  Both values lie in the weight space of `a` and have the torus commutator
  property modulo the root subgroup of `2a`. Such a tangent is unique
  (`IsTorusCommutatorTangent.eq_of_double`).
- `hasNoHigherRoots_of_two_nsmul_not_mem`: if neither `2a` nor any `n • a`
  with `n ≥ 3` is a root, then `a` has no higher multiples among the roots.
- `isBlockVectorLie_rootVectorLie`: on a nonmultipliable root, the root
  vector coordinate is a block vector coordinate. The root group of `2a`
  is trivial (`rootGroupPoints_eq_bot_of_not_mem_relativeRoots`), so the
  unmodified commutator property implies the one modulo `2a`. This repeats
  the private lemma `isBlockVectorLie_of_noHigherRoots` of the module
  `UnramifiedRootBlockCoordinates`.
- `rootVectorLie_one`: the root vector coordinate vanishes at the identity.

## Lattice membership and the formulas

- `MaximalUnramified.BuildingData.indivisibleRoot_nsmul_not_mem`: no
  `n • a` with `n ≥ 3` is a relative root
  (`nsmul_not_mem_of_three_le` of the relative root system).
- `blockVectorLie_add_mem_moyPrasadRootBlockLie`: let `θ` be any block
  vector coordinate at `a`, `v ∈ U_{a,x,t}` and `w ∈ U_{2a,x,t}`. Then
  `θ(v) + θ₂(w)` lies in the depth-`t` root block lattice. The root
  subgroup of `a` is represented by a smooth connected closed subgroup
  (`subgroup_isSmoothConnectedClosed_of_ne_zero`). For every depth it has a
  smooth integral model whose points map onto the root block
  (`exists_rootBlockModel_congruence`).
  `exists_blockVectorLie_of_models` gives a block vector coordinate `θ₀`
  that describes the mapped Lie lattices of these models. The mapped Lie
  lattice is the root block lattice
  (`map_lieLattice_eq_moyPrasadRootBlockLie`), and `θ(v) = θ₀(v)` by
  `IsBlockVectorLie.apply_eq`.
- `rootVectorLie_two_nsmul_commutator`: on the doubled-root factor, `θ₂`
  has the unmodified torus commutator property at `2a`
  (`rootVectorLie_commutator`; the factor lies in the root group of `2a` by
  `doubleFiltration_le_rootGroupPoints`).
- `exists_rootCoordinates_of_multipliable`: for a multipliable root,
  suppose a root comparison `ρ` sends `g = v w` to the class of
  `θV(v) + θ₂(w)` whenever this sum lies in the root block lattice. Then
  `ρ` has the representative formula with `θ = θV` and `θW = θ₂`; the
  membership is `blockVectorLie_add_mem_moyPrasadRootBlockLie`.
- `exists_rootCoordinates_of_nonmultipliable`: for a nonmultipliable root,
  suppose `ρ g` is the class of the root vector coordinate of `g` at `a`.
  Then `ρ` has the representative formula with `θ` the root vector
  coordinate at `a` and `θW = θ₂`. The doubled-root factor is trivial
  (`doubleFiltration_of_not_mem`), so `w = 1`, `v = g` and `θ₂(1) = 0`.
- `exists_rootCoordinates`: let `r ≤ s ≤ 2r`. Every specified root
  comparison `ρ` at an indivisible root `a` (`IsMoyPrasadRootHom`) has the
  representative formula. For a multipliable root the hypothesis of
  `exists_rootCoordinates_of_multipliable` is
  `moyPrasadRootHom_apply_of_multipliable`; for a nonmultipliable root the
  hypothesis of `exists_rootCoordinates_of_nonmultipliable` is
  `moyPrasadRootHom_apply_of_nonmultipliable`.

## Coefficient equivariance from the torus step

- `ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift.moyPrasadGalois_of_weaklyInducedGalois`:
  let `L` be a lift of an apartment of the unramified comparison torus,
  `x` a point of the apartment, `0 < r ≤ s ≤ 2r`, `hWeak` a proof that
  the upstairs centralizer torus of `L` is weakly induced, and `φ` a
  specified product comparison at the lifted point `L.e x` for these data
  (`IsMoyPrasadProductHom`). Assume that the base-changed group over the
  maximal unramified extension is smooth, and assume
  `WeaklyInducedMoyPrasadGaloisStatement`,
  the coefficient equivariance of the comparisons for weakly induced tori.
  Let `σ` be an `F`-automorphism of `K` and suppose `φ g` is the class of
  `X`. Then the Galois conjugate of `g` lies in the minimal congruent
  Moy–Prasad subgroup, the conjugate of `X` lies in the depth-`r` Lie
  lattice, and `φ` sends the conjugate of `g` to the class of the
  conjugate of `X`. The proof applies `moyPrasadGalois_of_representatives`
  (module `KPMoyPrasadGaloisProduct`). Its torus premise is
  `galois_torus_representatives` (module `KPMoyPrasadGaloisProduct`)
  applied to the assumption; its torus transport is
  `minimalCongruentMoyPrasadOfWeaklyInduced_torusConjugate` (module
  `KPMoyPrasadTorusGalois`). Its root premise is `galois_root_representatives`
  (module `KPMoyPrasadGaloisRoots`) applied to the representative formula
  `exists_rootCoordinates`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The two value formulas used here come from different constructions.
For nonmultipliable roots, the specified comparison is the congruence
construction from the vector models of §C.2 and Proposition C.5.1
(printed pp. 703–704, PDF pp. 734–735), which the proof of Theorem 13.5.1
(printed pp. 474–476, PDF pp. 505–507) uses; its value formula is
`moyPrasadRootHom_apply_of_nonmultipliable` (module
`KPMoyPrasadAdditiveRootComparison`). For multipliable roots, the formula
`moyPrasadRootHom_apply_of_multipliable` (module
`KPMoyPrasadRootComparisonProof`) comes from the unitary clause of
`IsMoyPrasadRootHom`: it uses the unitary coordinates of (C.4.1) and
Lemma C.4.2 (printed pp. 700–701, PDF pp. 731–732), with the Lie lattices
of §C.4.5 and §C.5.4 (printed pp. 702 and 705–706, PDF pp. 733 and
736–737). This formula covers the shallow depths where the printed
congruence step in the proof of Theorem 13.5.1 does not apply: for a
multipliable root, Proposition C.5.1 (printed p. 703) gives only a
two-depth shift under `q ≤ 2p`, which fails at `p = q = r - n` when
`0 < r < 1` and `n ≥ 1` is an integer. The intrinsic vector coordinates
follow the module `UnramifiedRootBlockCoordinates`.
