# Centralizers on a regular twisted norm fibre at a place of ℚ

The module `Langlands.Shimura.Unitary.HarrisClozelPlaceFibreCentralizers` identifies, at a place
`v` of `ℚ`, the twisted centralizer of a point of `G_ℚ(ℚ_v)` whose twisted norm is the point
`1 ⊗ a` of a regular unitary unit `a` with the centralizer of a corresponding point of the
rational unitary group `G₀(ℚ_v)`. The identification is conjugation by an element of
`G_ℚ(ℚ_v)` and is an isomorphism of topological groups. It is first proved for abstract
topological groups and then specialised.

## Setting

For a group `G` with an endomorphism `θ` and `y ∈ G`, the twisted centralizer
`twistedCentralizer θ y` is the subgroup of `c` with `c⁻¹ y θ(c) = y`; with `θ` the identity it is
the centralizer of `y`.

For the specialisation, `D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum
([`CMData`](CMData.md)) with `A` a central division algebra over `F`,
`G_ℚ = divisionRationalGroup D` the unit group scheme of `A` over `ℚ`, `θ_v =
divisionRationalLocalTwist D v` its twist at `v`, given in coordinates on the units of
`ℚ_v ⊗_ℚ A` by `θ_v(b) = (σ_v(b))⁻¹` with `σ_v` the scalar extension of the involution of `A`,
and `divisionRationalLocalPoint D v a` the point with coordinates
`1 ⊗ a` ([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md),
[`HarrisClozelDivisionRationalGoodPlaces`](HarrisClozelDivisionRationalGoodPlaces.md)).
`G₀ = D.rationalUnitaryGroupScheme` is the rational unitary group and `j_v` the map
`G₀(ℚ_v) → G_ℚ(ℚ_v)` induced by `unitaryDivisionInclusion D`
([`HarrisClozelUnitaryGoodLevels`](HarrisClozelUnitaryGoodLevels.md)). Regularity of `a ∈ Aˣ` is
`JacquetLanglands.IsRegular F A a`, separability of its reduced characteristic polynomial over
`F`.

## Results

Group theory, for a group `G`, an endomorphism `θ` and `p ∈ G`:

- `mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy c`: if `θ ∘ θ = id`,
  `θ p = p`, the elements commuting with `p` commute with each other, and `y θ(y) = p`, then
  `c` lies in the twisted centralizer of `y` if and only if `θ c = c` and `c` commutes with `p`.
- `commute_mul_inv_twist_of_conj θ p hp g hfix`: if `θ p = p` and `θ` fixes `g⁻¹ p g`, then
  `g θ(g)⁻¹` commutes with `p`.
- `fibreCentralizerConjEquiv hθ hp hC hy hj hrange hjθ hy'` (definition): with `G` a topological
  group and the hypotheses of the first result, let `j : H →* G` be a topological embedding whose
  image is the set of `θ`-fixed points, and `y' ∈ H` with `j y' = g⁻¹ p g`. This is an
  isomorphism of topological groups from the twisted centralizer of `y` onto the centralizer of
  `y'`, with `j (e c) = g⁻¹ c g` (`fibreCentralizerConjEquiv_apply`) and inverse
  `u ↦ g j(u) g⁻¹` (`fibreCentralizerConjEquiv_symm_apply`).

Algebra:

- `commute_of_commute_extendUnit a hB R x y hx hy`: for a `k`-algebra `B`, a unit `a` of `B`
  whose commutant is commutative and a flat commutative `k`-algebra `R`, two units of `R ⊗_k B`
  commuting with `1 ⊗ a` commute with each other.
- `commute_of_commute_regular hreg x y hx hy`: in a finite-dimensional central division algebra
  `A` over a field `F`, two elements commuting with a regular unit `a` commute with each other.

At a place `v` of `ℚ`:

- `divisionRationalLocalTwist_twist D v c`: `θ_v (θ_v c) = c`.
- `divisionRationalLocalTwist_localPoint D ha v`: for `a` unitary for the involution of `A`,
  `θ_v` fixes the point `1 ⊗ a`.
- `commute_of_commute_divisionRationalLocalPoint D hreg v c d hc hd`: for a regular unit `a`, two
  points of `G_ℚ(ℚ_v)` commuting with `1 ⊗ a` commute with each other.
- `mem_twistedCentralizer_divisionRationalLocalTwist_iff D ha hreg v hy c`: for `a` unitary and
  regular and `y θ_v(y) = 1 ⊗ a`, `c` lies in the twisted centralizer of `y` if and only if
  `θ_v c = c` and `c` commutes with `1 ⊗ a`.
- `exists_unitaryDivisionInclusion_eq_of_twist D v c hc` and
  `divisionRationalLocalTwist_unitaryDivisionInclusion D v u`: the points of `G_ℚ(ℚ_v)` fixed by
  `θ_v` are exactly the images `j_v u` of points `u ∈ G₀(ℚ_v)`.
- `placeFibreCentralizerEquiv D ha hreg v hy hy'` (definition): for `a` unitary and regular,
  `y ∈ G_ℚ(ℚ_v)` with `y θ_v(y) = 1 ⊗ a`, and `y' ∈ G₀(ℚ_v)` and `g ∈ G_ℚ(ℚ_v)` with
  `j_v y' = g⁻¹ (1 ⊗ a) g`, an isomorphism of topological groups from the twisted centralizer of
  `y` in `G_ℚ(ℚ_v)` onto the centralizer of `y'` in `G₀(ℚ_v)`, with
  `j_v (e c) = g⁻¹ c g` (`placeFibreCentralizerEquiv_apply`).

## Proofs

`mem_twistedCentralizer_iff_of_centralizer_comm`: applying `θ` to `y θ(y) = p` gives
`θ(y) y = p`, so `y` commutes with `p`. If `c⁻¹ y θ(c) = y`, multiplying this identity by its
image under `θ` gives `c⁻¹ p c = p`; then `c` and `y` commute, and the identity reduces to
`θ(c) = c`. Conversely, if `θ c = c` and `c` commutes with `p`, then `c` commutes with `y` and
`c⁻¹ y θ(c) = c⁻¹ y c = y`.

`fibreCentralizerConjEquiv`: for `c` in the twisted centralizer, `θ c = c` and `c` commutes with
`p`; by `commute_mul_inv_twist_of_conj` so does `w = g θ(g)⁻¹`, hence `c` commutes with `w`, which
gives `θ(g⁻¹ c g) = g⁻¹ c g`. So `g⁻¹ c g = j u` for some `u`, and `u` commutes with `y'` because
`j` is injective and `c` commutes with `p`. Conversely, for `u` commuting with `y'`, the element
`g j(u) g⁻¹` commutes with `p`, hence with `w`, which shows that it is `θ`-fixed. The two maps are
mutually inverse and multiplicative, the inverse map is continuous, and the forward map is
continuous because its composite with the embedding `j` is `c ↦ g⁻¹ c g`.

`commute_of_commute_extendUnit`: `baseChangeElementCentralizerUnits` identifies the units of
`R ⊗_k B` commuting with `1 ⊗ a` with the units of `R ⊗_k C`, where `C` is the commutant of `a`
in `B`. Since `C` is commutative, so is `R ⊗_k C`, by induction on pure tensors.
`commute_of_commute_regular` uses `divisionCentralizer_mul_comm`, the commutativity of the
centralizer of a regular unit, after disposing of zero elements.

At a place, the coordinates `FiniteAlgebraUnits.affinePointsEquiv` identify `G_ℚ(ℚ_v)` with the
units of `ℚ_v ⊗_ℚ A`, carrying `θ_v` to `b ↦ (σ_v(b))⁻¹`, the scalar extension `σ_v` of the
involution applied to a unit and followed by inversion
(`affinePointsEquiv_divisionRationalLocalTwist`), the point of `a` to `1 ⊗ a`, and `j_v` to the
inclusion of the unitary units (`affinePointsEquiv_unitaryDivisionInclusion`). The involution
property and the fixed point follow from these formulas and `a = (a⁻¹)^*`; the commutativity
follows from the two algebraic results with `R = ℚ_v`, which is flat over `ℚ`; the description of
the fixed points uses `D.rationalUnitaryAffinePointsEquiv`. `placeFibreCentralizerEquiv` is
`fibreCentralizerConjEquiv` for `θ_v`, `p = 1 ⊗ a` and `j = j_v`, which is a closed embedding by
`isClosedEmbedding_affinePointsTarget`.

## Scope

- `A` is a central division algebra over `F`, and `a` is assumed unitary and regular; the
  general group-theoretic results assume instead that the elements commuting with `p` commute
  with each other.
- The correspondence is stated for the points over one completion `ℚ_v`; the existence of `y'`
  and `g` is a hypothesis.

## Origin

In Clozel's stable comparison of the twisted trace formula for the quadratic base change of a
unitary group with the trace formula of the unitary group, the twisted centralizer of an element
`y` whose norm is regular is an inner form of the centralizer of a representative of the stable
norm class in the quasi-split unitary group `U₀` (Clozel 1991, §4.3, printed p. 122, paragraph
after (4.6)); whether the stable norm class comes from the actual unitary group is treated
separately (§4.4, printed p. 125, (4.15)(ii)). It is not the ordinary centralizer of the ambient
product `y θ(y)` in `G_ℚ(ℚ_v)`, which can be larger.

The module proves a different, more specific statement. Given an actual point `y'` of the
rational unitary group with `j_v(y') = g⁻¹ (1 ⊗ a) g`, conjugation by `g` gives an isomorphism of
topological groups from the twisted centralizer of `y` in `G_ℚ(ℚ_v)` onto the centralizer of `y'`
in `G₀(ℚ_v)`. It is derived directly from the definitions and the Library's commutativity of
centralizers of regular elements (`divisionCentralizer_mul_comm`) and of their base changes
(`baseChangeElementCentralizerUnits`).
