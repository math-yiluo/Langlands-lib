# Chambers of the rational parabolics with a given Levi

Module `Langlands.Endoscopy.Weighted.FacetChamberDictionary`.

For inherited data `Y : Inherited t S W v₀ e P` (a chart `Y.C` of `G` with roots `R`, a
restricted chart `Y.M` with roots `S` as the Levi `M`, and the finite family `Y.parabolics` of
rational parabolics with Levi `M`), this module attaches to each rational parabolic with Levi
`M` a chamber of the root vectors of `G` on the central flat `t.inside e S` of `S`, and to each
rational parabolic `J : Y.Parabolic T q` the face of its roots outside `T`. It shows that the
chamber map is injective and that it turns inclusion of parabolics into inclusion of faces in
chambers. These are the combinatorial parts of the chamber dictionary of Arthur (Arthur, *The
trace formula in invariant form*, Ann. of Math. 114 (1981), §§1–2): the parabolics
`P ∈ 𝓟(M)`, those with Levi component `M`, correspond to the chambers of `𝔞_M`, and for each
such `P` the parabolics `Q ⊇ P` correspond to the faces of the chamber of `P`. A parabolic that
merely contains `M` need not have Levi component `M`: for a proper Levi `M`, the group `G`
contains `M` and has Levi component `G`; its face is `𝔞_G`, the common kernel of all roots on
`𝔞_M`, encoded by the empty set of positive root vectors. The chamber map here is defined only
on the parabolics with Levi component `M`. The surjectivity of the dictionary and the height and positivity statements of the
chamber dictionary `FaceChamberStatement` are not in this file.

## The pairing of a rational parabolic

`Chart.Restricts.pairing hl Q` is, for a restricted chart `hl : C.Restricts L h l` and a
rational parabolic `Q : LocalParabolic Bm l` with Levi `L`, an integral pairing
`w : D.X →ₗ[ℤ] ℤ` of a rational cocharacter `ψ` in the apartment of `C` whose dynamic
parabolic is `Q` and whose centralizer is `L`. Such a cocharacter exists by
`Chart.Restricts.exists_direction` (module `FacetChartDirection`); the pairing is a choice of
it, and `Restricts.exists_cocharacter` returns the cocharacter with its three properties.

- `Restricts.pairing_root_eq_zero_iff`: for `a ∈ R`, `w (root a) = 0 ↔ a ∈ T`
  (`Restricts.pairing_eq_zero_iff`, since the centralizer is `L`).
- `Restricts.range_le_iff`: for two such parabolics `Q`, `Q'` (with restricted-chart Levis
  `L`, `L'`), `range Q.p ≤ range Q'.p` iff every `a ∈ R` with `0 ≤ w (root a)` has
  `0 ≤ w' (root a)`. The ranges are the dynamic parabolics of the two cocharacters, and the
  sign criterion `InApartment.parabolic_le_iff` (module `FacetApartmentSigns`) applies.
- `Restricts.mem_iff_pairing_nonneg`: if the Lie algebra of `Q.p`, in apartment coordinates,
  consists of the vectors whose root coordinates vanish outside a set `q`, then for `a : R`,
  `a ∈ q ↔ 0 ≤ w (root a)`. The proof compares this description with
  `InApartment.mem_range_iff_of_parabolic` (root coordinates vanish on the roots of negative
  pairing) at the vector with root coordinate `1` at `a` and `0` elsewhere.
- `Restricts.pairing_mem_flat`: the real cocharacter of `w` lies in the fixed apartment
  (`InApartment.symm_realDirection_mem_flat`), so `Transport.flatDirection` gives a point of
  `t.flat e ∅` whose inner product with the root vector of `a` is `w (root a)`.
- `Chart.neg_mem_roots`: the roots of a chart are closed under negation
  (`Chart.exists_neg_root`), the hypothesis of the sign combinatorics of `FacetChamberSigns`.

## Chambers of the parabolics with Levi `M`

`Inherited.chamberOf Y Q` is the set of root vectors positive at the point of the pairing of
`Q` (for `Q : LocalParabolic Y.base.model Y.i`, with the restriction `Y.levi`).

- `chamberOf_mem`: it is a chamber, an element of
  `GMFamily.parabolics (t.rootVectors e R) (t.inside e S)`. The point lies in the central flat
  of `S` because the pairing vanishes on `S`, and it is regular because the pairing vanishes
  only on `S` (`Transport.posSet_mem_parabolics`).
- `chamberOf_subset_iff`: `chamberOf Q' ⊆ chamberOf Q ↔ range Q.p ≤ range Q'.p`, from
  `Transport.posSet_flatDirection_subset_iff` and `Restricts.range_le_iff`.
- `chamberMap Y b` is the chamber of the parabolic `Y.parabolics.chart b`, and
  `chamberMap_injective`: equal chambers give mutual inclusion of the parabolics, hence equal
  ranges, hence equal indices by `Y.parabolics.distinct`.

## The face of a rational parabolic

For `J : Y.Parabolic T q`, the parabolic `J.Q` has Levi the restricted chart `J.L` with roots
`T` (restriction `J.restricts`), and its Lie algebra is described by `J.lie`.

- `Parabolic.mem_roots_iff`: for `a : R`, `a ∈ q ↔ 0 ≤ w_J (root a)`
  (`Restricts.mem_iff_pairing_nonneg` with `J.lie`); `Parabolic.pairing_eq_zero_iff`:
  for `a ∈ R`, `w_J (root a) = 0 ↔ a ∈ T`.
- `Parabolic.facePoint J` is the point of `t.flat e ∅` of `w_J`, and
  `Parabolic.posSet_facePoint`: the root vectors positive at it are the root vectors of
  `q \ T` (using `q ⊆ R`, `J.roots`).
- `Parabolic.rootVectors_mem_faces`: the root vectors of `q \ T` form a face of the root
  vectors on `t.inside e S` (the face point lies in the central flat of `S` since `S ⊆ T`).
- `Parabolic.leviRoots_rootVectors`: the Levi root vectors of this face are the root vectors
  of `T` (`Transport.leviRoots_posSet_flatDirection`; the zeros of `w_J` on `R` are `T`).
- `Parabolic.range_le_iff`: the parabolic `Y.parabolics.chart b` lies in `J.Q` exactly when its
  chamber contains the root vectors of `q \ T`; both sides are the same sign condition, by
  `Restricts.range_le_iff` and `Transport.posSet_flatDirection_subset_iff`.

These are the `face`, `levi` and `chamber` fields of `Inherited.Parabolic.FaceData`
(module `FacetWeightSplitReduction`) for a dictionary whose value at `b` is `chamberMap Y b`.
