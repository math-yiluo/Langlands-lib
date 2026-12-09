# Centralizers on a regular twisted norm fibre over the adeles of ℚ

The module `Langlands.Shimura.Unitary.HarrisClozelAdelicFibreCentralizers` is the adelic
counterpart of [`HarrisClozelPlaceFibreCentralizers`](HarrisClozelPlaceFibreCentralizers.md). It
identifies, by conjugation, the twisted centralizer in `G_ℚ(𝔸_ℚ)` of a point whose twisted norm is
the point `1 ⊗ a` of a regular unitary unit `a` with the centralizer of a corresponding point of
`G₀(𝔸_ℚ)`. It shows that this identification is the local one at every place, and that at a
place where the conjugating element lies in the good level the local identification matches the
good levels.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum ([`CMData`](CMData.md))
with `A` a central division algebra over `F`. `G_ℚ = divisionRationalGroup D` is the unit group
scheme of `A` over `ℚ`, with coordinates `(𝔸_ℚ ⊗_ℚ A)ˣ` on its adelic points and the twist
`θ = divisionRationalAdelicTwist D`, given in these coordinates by `θ(b) = (σ_𝔸(b))⁻¹` with `σ_𝔸`
the scalar extension of the involution of `A`
([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)).
`G₀ = D.rationalUnitaryGroupScheme` is the rational unitary group, and `j` the map
`G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` induced by `unitaryDivisionInclusion D` (`AdelicGroupPoints.map`), with
local maps `j_v : G₀(ℚ_v) → G_ℚ(ℚ_v)` and good levels `divisionGoodLevels D v`,
`unitaryGoodLevels D v` ([`HarrisClozelUnitaryGoodLevels`](HarrisClozelUnitaryGoodLevels.md)).
Regularity of `a ∈ Aˣ` is `JacquetLanglands.IsRegular F A a`, separability of its reduced
characteristic polynomial over `F`; `twistedCentralizer θ y` is the subgroup of `c` with
`c⁻¹ y θ(c) = y`.

## Results

- `divisionRationalAdelicPoint D` (definition): the homomorphism `Aˣ → G_ℚ(𝔸_ℚ)` sending `a` to
  the point with coordinates `1 ⊗ a` (`rcoord_divisionRationalAdelicPoint`); its component at a
  place `v` is `divisionRationalLocalPoint D v a` (`atPlace_divisionRationalAdelicPoint`).
- `divisionRationalAdelicTwist_twist D c`: `θ (θ c) = c`.
- `divisionRationalAdelicTwist_adelicPoint D ha`: for `a` unitary for the involution of `A`, `θ`
  fixes the point `1 ⊗ a`.
- `commute_of_commute_divisionRationalAdelicPoint D hreg c d hc hd`: for a regular unit `a`, two
  points of `G_ℚ(𝔸_ℚ)` commuting with `1 ⊗ a` commute with each other.
- `rcoord_map_unitaryDivisionInclusion D u`: the coordinates of `j u` are the unitary coordinates
  of `u`. `exists_map_unitaryDivisionInclusion_eq_of_twist D c hc` and
  `divisionRationalAdelicTwist_map_unitaryDivisionInclusion D u`: the points fixed by `θ` are
  exactly the images `j u`. `atPlace_map_unitaryDivisionInclusion D v u`: the component at `v`
  of `j u` is `j_v` of the component of `u`.
- `adelicFibreCentralizerEquiv D ha hreg hy hy'` (definition): for `a` unitary and regular,
  `y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a`, and `y' ∈ G₀(𝔸_ℚ)` and `g ∈ G_ℚ(𝔸_ℚ)` with
  `j y' = g⁻¹ (1 ⊗ a) g`, an isomorphism of topological groups from the twisted centralizer of `y`
  in `G_ℚ(𝔸_ℚ)` onto the centralizer of `y'` in `G₀(𝔸_ℚ)`, with `j (e c) = g⁻¹ c g`
  (`adelicFibreCentralizerEquiv_apply`).
- `atPlace_mul_divisionRationalLocalTwist D hy v`, `affinePointsTarget_atPlace_eq_conj D hy' v`
  and `atPlace_mem_twistedCentralizer D hc v`: the components at `v` of `y`, `y'` and of a point
  `c` of the twisted centralizer of `y` satisfy the local hypotheses: `y_v θ_v(y_v) = 1 ⊗ a`,
  `j_v y'_v = g_v⁻¹ (1 ⊗ a) g_v`, and `c_v` lies in the twisted centralizer of `y_v`.
- `atPlace_adelicFibreCentralizerEquiv D ha hreg hy hy' c v`: the component at `v` of `e c` is
  the image of `c_v` under the local correspondence `placeFibreCentralizerEquiv` for `y_v`, `y'_v`
  and `g_v`.
- `placeFibreCentralizerEquiv_mem_unitaryGoodLevels_iff D ha hreg v hy hy' hg c`: in the local
  correspondence at `v`, if `g` lies in the good level of `G_ℚ(ℚ_v)`, the correspondent of `c` lies
  in the good level of `G₀(ℚ_v)` if and only if `c` lies in the good level of `G_ℚ(ℚ_v)`.

## Proofs

The statements about the adelic point and the twist are read off in the coordinates
`(𝔸_ℚ ⊗_ℚ A)ˣ`, using `rcoord_divisionRationalAdelicTwist`, `affinePointsEquiv_atPlace`,
`affinePointsEquiv_unitaryDivisionInclusion` and `D.rationalUnitaryAffinePointsEquiv`, as in the
local case. Commutativity follows from `commute_of_commute_extendUnit` with `R = 𝔸_ℚ`, flat over
`ℚ`, and `commute_of_commute_regular`. `adelicFibreCentralizerEquiv` is
`fibreCentralizerConjEquiv` for `θ`, `p = 1 ⊗ a` and `j`, a closed embedding by
`isClosedEmbedding_map`.

The local hypotheses follow by applying the homomorphism `atPlace` and
`atPlace_divisionRationalAdelicTwist`, `atPlace_divisionRationalAdelicPoint` and `atPlace_map`.
For the compatibility, both sides are compared after applying the injective map `j_v`: by
`placeFibreCentralizerEquiv_apply` the right side becomes `g_v⁻¹ c_v g_v`, and the left side
becomes the component at `v` of `j (e c) = g⁻¹ c g`. For the good levels, `j_v (e c) = g⁻¹ c g`
and the good level is a subgroup containing `g`.

## Scope

- `A` is a central division algebra over `F`, and `a` is assumed unitary and regular; the existence
  of `y'` and `g` is a hypothesis.
- The module identifies the centralizers as topological groups. It does not compare Haar measures
  or orbital integrals.

## Origin

In Clozel's stable comparison of the twisted trace formula for the quadratic base change of a
unitary group with the trace formula of the unitary group, the twisted centralizer of an element
whose norm is regular is an inner form of the centralizer of a representative of the stable norm
class in the quasi-split unitary group `U₀` (Clozel 1991, §4.3, printed p. 122, paragraph after
(4.6)); whether the stable norm class comes from the actual unitary group is treated separately
(§4.4, printed p. 125, (4.15)(ii)). It is not the ordinary centralizer of the ambient product
`y θ(y)` in `G_ℚ(𝔸_ℚ)`, which can be larger.

The module proves a different, more specific statement: given an actual point `y'` of the rational
unitary group with `j(y') = g⁻¹ (1 ⊗ a) g`, conjugation by `g` gives an isomorphism of topological
groups from the twisted centralizer of `y` in `G_ℚ(𝔸_ℚ)` onto the centralizer of `y'` in
`G₀(𝔸_ℚ)`, whose component at each place is the local isomorphism of
[`HarrisClozelPlaceFibreCentralizers`](HarrisClozelPlaceFibreCentralizers.md). This is what lets
the centralizer measures of the twisted orbital integral of `y` and of the orbital integral of `y'`
be compared place by place. It is derived from the local counterpart and the definitions.
