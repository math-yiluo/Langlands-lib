# The centralizer Moy–Prasad isomorphism when the centralizer is a torus

This module belongs to the Library's Kaletha–Prasad Bruhat–Tits development
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, cited as KP). It
contains one statement, `MinimalCongruentCentralizerTorusIsomorphismStatement`,
and no proofs. It imports the Library modules
`Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement` and
`Langlands.Geometry.Building.KPMoyPrasadLieLattices`.

## Setting

`F` is a nonarchimedean local field, `G` an affine group scheme over `F` and
`P : ParahoricBuildingData G` a parahoric building datum. `P.centralizer.Z` is
the centralizer `Z = Z_G(S)` of the maximal split torus `S` of `P`, and `K` is
the maximal unramified extension of `F`.

The statement uses the following objects, all defined in the Library.

- `IsTorus P.centralizer.Z` (`Langlands.GroupScheme.IsTorus`, module
  `Langlands.GroupScheme.Torus.Lattice`): `Z` becomes a split torus after base
  change to some field extension of `F`.
- `P.minimalCongruentCentralizerPoints r` (module
  `Langlands.Geometry.Building.KPMinimalCongruentCentralizer`) is the subgroup
  `Z(F)_r` of `Z(F)` of KP §9.8 (printed pp. 374–375) for the minimal congruent
  torus filtration: the inverse image under `Z(F) → Z(K)` of the Moy–Prasad
  group `Z(K)_{x₀,r}` of `Z_K`, where `x₀` is the unique point of the reduced
  building of `Z`, taken in the apartment of the special-torus lift chosen in
  the definition. KP write `Z(k)_r = Z(K)_{x,r} ∩ Z(k)`.
- `hZ : CentralizerModelStatement` (module
  `Langlands.Geometry.Building.KPMoyPrasadModelStatements`) is the statement of
  KP 13.3.3 (printed pp. 470–471) that for every `r ≥ 0` there is a smooth model
  `𝒵_r` of `Z` over `𝒪_F` with geometrically connected fibres, whose integral
  points are `Z(F)_r` over `𝒪_F` and `Z(K)_{x₀,r}` over the integers of `K`, and
  whose integral points over the integers of `K` map onto `Z(K) ∩ G(K)_{x,r}`
  in `G(K)` for every point `x` of the apartment of `P` and every apartment
  lift.
- `P.centralizerModelLie hZ r` (module
  `Langlands.Geometry.Building.KPMoyPrasadLieLattices`) is the lattice
  `𝔷_r = Lie(𝒵_r)` in the Lie algebra of `Z`, for the model `𝒵_r` chosen from
  `hZ`.
- `MoyPrasadAlternative F G r s` (module
  `Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement`) is the
  disjunction of the three conditions that KP §13.5 imposes before Theorem
  13.5.1 (printed p. 474):
  1. a maximally split maximal torus of `G_K` is weakly induced, and `s ≤ 2r`;
  2. `r = r₀ + n` with `0 ≤ r₀ < 1` and `n` a positive integer, and
     `s ≤ r₀ + 2n`;
  3. `s ≤ 2r ≤ r + 1`.

## The statement

`MinimalCongruentCentralizerTorusIsomorphismStatement` says: for every `F`,
`G`, `P` and `hZ` as above such that `Z` is a torus, and every `0 < r ≤ s` with
`MoyPrasadAlternative F G r s`,

`HasMoyPrasadQuotientIso (Z(F)_r) (Z(F)_s) (𝔷_r) (𝔷_s)`.

By the definition of `HasMoyPrasadQuotientIso` this means that some surjective
homomorphism from `Z(F)_r` to the additive quotient `𝔷_r / (𝔷_s ∩ 𝔷_r)` has
kernel `Z(F)_s ∩ Z(F)_r`. When `Z(F)_s ⊆ Z(F)_r` and `𝔷_s ⊆ 𝔷_r`, this is an
isomorphism of abstract groups `Z(F)_r / Z(F)_s ≅ 𝔷_r / 𝔷_s`, the centralizer
component of the isomorphism of KP Theorem 13.5.1 (1).

The statement is `MinimalCongruentCentralizerIsomorphismStatement` (module
`Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism`) with the
single extra hypothesis `IsTorus P.centralizer.Z`, placed after `hZ`: the
quantifiers, the subgroups, the lattices, the alternatives and the conclusion
are the same. That statement therefore implies this one. The hypothesis holds
when `G` is quasi-split, since the centralizer of a maximal split torus of a
quasi-split connected reductive group is a maximal torus.

## Why the torus case is singled out

KP prove Theorem 13.5.1 (1) on printed pp. 475–476. Under alternative (2) they
apply Proposition A.5.19 to the model `𝒢_{x,r₀}`. Under alternatives (1) and
(3) they first work over `K`, where `G` is quasi-split: the isomorphism for a
maximally split maximal torus `T` of `G_K` comes from Proposition B.6.9 under
alternative (1) and from Proposition B.10.17 under alternative (3). They then
descend to `F` using the vanishing of `H¹(Gal(K/F), G(K)_{x,s})` and of the
corresponding Lie algebra cohomology. For a general `Z` the group `Z_K` need
not be a torus, and the centralizer component needs this descent.

When `Z` is a torus, so is `Z_K`; it has no roots, its reduced building is a
point, and its Moy–Prasad groups (KP Definition 13.2.1) are the groups `Z(K)_r`
of its minimal congruent filtration (KP Definition B.10.8). Then
`Z(F)_r = Z(K)_r ∩ Z(F)` is the minimal congruent filtration of the `F`-torus
`Z`, which KP Definition B.10.8 (4) defines by `T(k)_r = T(K)_r ∩ T(k)` for a
torus `T` over `k` (this point is added in the authors' corrections of
1 November 2024, p. 50). The Library defines this
filtration of an `F`-torus as `minimalCongruentBasePoints` (module
`Langlands.Geometry.Building.TorusFiltration.Points`). Smooth models over
`𝒪_F` are determined by their integral points over the integers of `K` (KP
Corollary 2.10.11), so `𝒵_r` is then the descent to `𝒪_F` of the model of
`Z(K)_r` (Remark B.10.15 of the corrections, p. 50), and `𝔷_r` is its Lie
lattice over `𝒪_F`. The Lie lattice over the integers of `K` of the model of
`Z(K)_r` is what the Library defines as `minimalCongruentLie` (module
`Langlands.Geometry.Building.TorusFiltration.Lie`).
The statement then becomes the Moy–Prasad isomorphism for the minimal
congruent filtration of the `F`-torus `Z`, which KP treat in Appendix B
(Propositions B.6.9, B.10.16 and B.10.17). Proposition B.6.9 needs a weakly
induced torus, while alternative (1) is a condition on a maximally split
maximal torus of `G_K`; passing from one to the other is a further step of
this reduction.

This module states none of these identifications. It does not compare
`P.minimalCongruentCentralizerPoints r` with `minimalCongruentBasePoints`, or
`P.centralizerModelLie hZ r` with a Lie filtration of the torus `Z`.

## Sources

- KP, Theorem 13.5.1 (1) and the three conditions before it: printed p. 474
  (PDF p. 505); its proof: printed pp. 475–476 (PDF pp. 506–507).
- KP §9.8, the groups `Z(k)_r`: printed pp. 374–375 (PDF pp. 405–406).
- KP 13.3.3, the models `𝒵_r` and lattices `𝔷_r`: printed pp. 470–471 (PDF
  pp. 501–502).
- KP Corollary 2.10.11: printed p. 124 (PDF p. 155). KP Proposition B.6.9:
  printed p. 673 (PDF p. 704). KP Definition B.10.8: printed p. 690 (PDF
  p. 721). KP Propositions B.10.16 and B.10.17: printed pp. 694–695 (PDF
  pp. 725–726).
- Kaletha–Prasad, corrections and additions of 1 November 2024: the
  corrections to Chapter 13 (p. 49) do not concern Theorem 13.5.1; p. 50 adds
  Definition B.10.8 (4) and Remark B.10.15.
