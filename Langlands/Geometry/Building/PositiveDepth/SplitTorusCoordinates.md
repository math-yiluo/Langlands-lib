# The minimal congruent filtration of a split torus in coordinates

Module `Langlands.Geometry.Building.PositiveDepth.SplitTorusCoordinates`, namespace
`Langlands.Geometry.Building`, at an arbitrary universe `u`. It computes the minimal congruent
filtration of the split torus `T = 𝔾ₘ^I` over a nonarchimedean local field `F` in the coordinates
`T(F) ≃ (Fˣ)^I`, and the indices between its members. These are the group-theoretic facts behind
`SplitTorusPositiveDepthStatement`; the module proves no part of that statement by itself.

## Objects

`k` and `L` are fields; `ω` is an additive valuation with values in `WithTop ℝ`, and
`addValuationUnitFiltration ω r` (`Langlands.LocalField.AddValuationUnitFiltration`) is the
subgroup of units `x` with `ω(x) = 0` and `r ≤ ω(x - 1)`. `characterCongruence ω G r` is the
subgroup of rational points `g` with `χ(g) ∈ addValuationUnitFiltration ω r` for every rational
character `χ`, and `extendedCharacterCongruence k L ω G r` is its pullback along extension of
scalars from `k` to `L`.

For the local results, `F` is a nonarchimedean local field, `K = inertiaFixedField F` its maximal
unramified extension inside `Ω = SeparableClosure F`, `ν = algebraicExtensionAddValuation F Ω`
the valuation of `Ω` normalized so that it extends `ord F`, `U^n = FML.unitFiltration F n`
(so `U^n = 1 + 𝔪^n` for `n ≥ 1`), and `q = Nat.card 𝓀[F]`.
`T = splitTorus.commGroupScheme (Spec F) I` with `I` finite, and
`minimalCongruentBasePoints F T hS r` (`TorusFiltration.Points`) is `T(F)_r`, the inverse image
under extension of scalars `T(F) → T(K)` of the minimal congruent subgroup `T(K)_r` of the scalar
extension of `T` to `K` (KP Definition B.10.8, as amended in its 2024 corrections: `T(F)_r =
T(K)_r ∩ T(F)`). The hypothesis `hS` says that this scalar extension is a torus.
`splitTorus.affinePointsEquiv I (𝟙 _)` is the coordinate isomorphism `T(F) ≃* (I → Fˣ)`.

## Results

Character congruence of split tori:

- `mem_characterCongruence_map_iso_iff`: an isomorphism of group schemes `e : G ≅ H` matches
  `characterCongruence ω G r` with `characterCongruence ω H r`.
- `mem_characterCongruence_gm_iff`: on `𝔾ₘ` over `k`, a point is in `characterCongruence ω _ r`
  exactly when its coordinate is in `addValuationUnitFiltration ω r`.
- `mem_characterCongruence_splitTorus_iff`: on `𝔾ₘ^I` (with `I` a `Fintype`), a point is in
  `characterCongruence ω _ r` exactly when every coordinate is.
- `tuplePoint_affinePointsEquiv`: the point `BoundedTorusOrbits.tuplePoint I t` with the
  coordinates `t` of a point `x` is `x`.
- `tuplePoint_mem_extendedCharacterCongruence_iff`: for `t : I → kˣ`, the point with coordinates
  `t` is in `extendedCharacterCongruence k L ω _ r` exactly when the image of every `t i` in `Lˣ`
  is in `addValuationUnitFiltration ω r`.

A product index:

- `relIndex_pi_const`: for subgroups `H, K` of a group `G` and a finite type `J`,
  `[K^J : H^J] = [K : H]^|J|`, where `H^J = Subgroup.pi Set.univ (fun _ => H)`.

Local results (`r, s : ℝ≥0`):

- `units_map_mem_addValuationUnitFiltration_iff`: for `r > 0` and `a ∈ Fˣ`, the image of `a` in
  `Ωˣ` is in `addValuationUnitFiltration ν r` exactly when `a ∈ U^⌈r⌉`.
- `splitTorus_unramifiedBaseChange_isAffine`: the scalar extension of `T` to `K` is affine (an
  instance; it is needed to form `minimalCongruentBasePoints`).
- `splitTorus_map_baseChangeIso_inv_mem_iff`: the coordinate isomorphism
  `splitTorus.baseChangeIso` between `𝔾ₘ^I` over `K` and the scalar extension of `T` matches the
  extended character congruence `extendedCharacterCongruence K Ω ν _ r` of `𝔾ₘ^I` over `K` with
  `localGeometricCharacterCongruence F _ r` of the scalar extension of `T`.
- `mem_minimalCongruentBasePoints_splitTorus_iff`: for `r > 0`, a point `z ∈ T(F)` is in
  `T(F)_r` exactly when every coordinate of `z` is in `U^⌈r⌉`.
- `minimalCongruentBasePoints_splitTorus_eq_comap`: the same fact as an equality of subgroups,
  `T(F)_r = (U^⌈r⌉)^I`, pulled back along the coordinate isomorphism.
- `relIndex_minimalCongruentBasePoints_splitTorus`: for `0 < r ≤ s`,
  `(T(F)_s).relIndex (T(F)_r) = q^((⌈s⌉ - ⌈r⌉)·|I|)`, with `⌈·⌉₊` the natural ceiling.

## Mathematical content

KP Corollary B.10.13 says that for an induced torus the minimal congruent filtration is the
standard filtration; for `𝔾ₘ^I` over `K` and `r > 0` this is `(1 + 𝔪_K^⌈r⌉)^I`, and its
intersection with `T(F)` is `(1 + 𝔪^⌈r⌉)^I`. Since `[U^a : U^b] = q^(b-a)` for `1 ≤ a ≤ b`, the
index of `T(F)_s` in `T(F)_r` is `q^((⌈s⌉ - ⌈r⌉)|I|)`.

## Proofs

`mem_characterCongruence_map_iso_iff` applies `map_characterCongruence_le` to `e.hom` and to
`e.inv`. For `𝔾ₘ`, the identity character gives one direction of `mem_characterCongruence_gm_iff`;
for the other, every endomorphism of `𝔾ₘ` is a power map (`gmEndEquiv`), and the subgroup is closed
under integer powers. For `𝔾ₘ^I`, a congruent point has congruent coordinates by functoriality
along the projections `splitTorus.proj`; conversely, a point is the product of its coordinates
placed by the inclusions `splitTorus.single` (`splitPoint_decomposition`), each of which is
congruent by functoriality. `tuplePoint_mem_extendedCharacterCongruence_iff` rewrites the
extension of scalars of the point with coordinates `t` as the point with the extended coordinates
through `splitTorus.baseChangeIso` (`BoundedTorusOrbits.baseChangeIso_inv_tuplePoint`) and then
uses the two previous lemmas.

`relIndex_pi_const` identifies `K^J` with the range of the injective homomorphism
`(J → K) → (J → G)`, pulls `H^J` back to `(H ∩ K)^J` inside `K^J`, and uses
`Subgroup.index_pi`.

`units_map_mem_addValuationUnitFiltration_iff` reduces both sides to inequalities for the
valuation of `a - 1`: `ν` restricts to `ord F` on `F`
(`algebraicExtensionAddValuation_base_of_ord_eq`), and for an integer `m`, `r ≤ m` holds exactly
when `⌈r⌉ ≤ m` (`Int.ceil_le`); `FML.mem_unitFiltration_iff_of_pos`
(`Langlands.LocalField.UnitFiltrationIndex`) describes `U^⌈r⌉` by the same inequality.

`mem_minimalCongruentBasePoints_splitTorus_iff` writes `z` as the point with coordinates
`t : I → Fˣ`. The scalar extension of `T` to `K` is split, hence induced
(`GeneralLinearParahoric.isInducedTorus_of_isSplitTorus`), so its minimal congruent subgroup is
the standard one (`points_eq_standard_of_induced`), which at positive depth is the geometric
character congruence (`localTorusFiltration_eq_geometric_of_induced`). The extension of scalars of
`z` is the image under `splitTorus.baseChangeIso` of the point with the coordinates of `t`
extended to `K`, and `splitTorus_map_baseChangeIso_inv_mem_iff` and
`tuplePoint_mem_extendedCharacterCongruence_iff` turn membership into the condition that every
coordinate, mapped to `Ω` through `K`, is in `addValuationUnitFiltration ν r`; the map `F → K → Ω`
is `F → Ω`, and `units_map_mem_addValuationUnitFiltration_iff` concludes. The lemmas
`splitTorus_map_baseChangeIso_inv_mem_iff` and `mem_minimalCongruentBasePoints_splitTorus_iff`
are elaborated with `maxHeartbeats 400000`.

`minimalCongruentBasePoints_splitTorus_eq_comap` is the previous lemma, subgroup by subgroup.
`relIndex_minimalCongruentBasePoints_splitTorus` rewrites both groups in this form, moves the
relative index through the pullback along the surjective coordinate isomorphism
(`Subgroup.relIndex_comap`, `Subgroup.map_comap_eq_self_of_surjective`), and applies
`relIndex_pi_const` and `FML.relIndex_unitFiltration` with `1 ≤ ⌈r⌉ ≤ ⌈s⌉`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`: Definition B.10.8 (printed p. 690, PDF p. 721) and
Corollary B.10.13 (printed p. 692, PDF p. 723), with Definition B.10.8 as amended in
`kaletha-prasad-2024-corrections` (version of 1 November 2024, PDF p. 50).
