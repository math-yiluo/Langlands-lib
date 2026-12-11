# Stable fibre matching at a prime from the places above it

The module `Langlands.Shimura.Unitary.HarrisClozelRationalPlaceProduct` (namespace
`Langlands.Shimura.HarrisClozel`) splits the local data of the Harris division datum at a rational
prime `q` into the local data at the places `u` of `E` above `q`, and proves that stable matching
at `q` (`IsPlaceStableFibreMatching`, module `HarrisClozelPlaceStableFibreMatching`) follows from
stable matching at each place `u`, for product functions and product measures.

## Setting

`D : CentralSimpleUnitaryData E F A n` is the datum of the module
`HarrisClozelAbstractStableMatching` (section `Place`): `E` totally real, `F/E` a totally complex
quadratic extension, `A` a central division algebra over `F` with the involution
`D.involution` over `E`; from `placeFactorsEquiv` on, `A` is also assumed finite dimensional
over `E`. `G_ℚ = divisionRationalGroup D` is the group scheme over `ℚ` of units of `A`, with the
twist
`divisionRationalLocalTwist D v` at a place `v` of `ℚ`, and
`G₀ = D.rationalUnitaryGroupScheme` its unitary group, embedded by
`unitaryDivisionInclusion D`. For a finite place `u` of `E`, the ring `E_u ⊗_E A` carries the
module topology over the completion `E_u`, its units the Borel σ-algebra, and
`U_u = (D.involution.baseChange E_u).unitary` the subspace topology and its Borel σ-algebra; these
are the scoped instances of the namespace `PlaceFactor` (`open scoped PlaceFactor`).

## Definitions

- `fixedPointsContinuousEquiv eG hθe hj hrange hjθ hj₂ hrange₂ hjθ₂ : H ≃ₜ* H₂`: for
  `eG : G ≃ₜ* G₂` with `eG (θ x) = θ₂ (eG x)` and embeddings `j : H → G`, `j₂ : H₂ → G₂` onto
  the fixed points of `θ` and `θ₂`, the map `u ↦ j₂⁻¹ (eG (j u))`;
  `fixedPointsContinuousEquiv_apply : j₂ (e u) = eG (j u)`.
- `piReindexEquiv σ : (Π k, X k) ≃ₜ* Π i, X (σ i)` for a bijection `σ` of index sets, with
  `piReindexEquiv_apply : piReindexEquiv σ x i = x (σ i)`.
- `placeFactorTwist D u`: the twist `x ↦ σ_u(x)⁻¹` of `(E_u ⊗_E A)ˣ`, for the scalar extension
  `σ_u` of `D.involution` to `E_u`; `placeFactorPoint u a`: the point `1 ⊗ a`.
- `placeFactorsEquiv D q : G_ℚ(ℚ_q) ≃ₜ* Π_{u ∣ q} (E_u ⊗_E A)ˣ`, the product over
  `FinitePlacesAbove E q`, composed of the Library's `affinePointsContinuousEquiv` and
  `placeUnitsContinuousEquiv`.
- `placeFactorsFinEquiv D q σ : G_ℚ(ℚ_q) ≃ₜ* Π_{i < m} (E_{σ i} ⊗_E A)ˣ` for an enumeration
  `σ : Fin m ≃ FinitePlacesAbove E q`, and
  `placeFactorsUnitaryEquiv D q σ : G₀(ℚ_q) ≃ₜ* Π_{i < m} U_{σ i}`, its restriction to the fixed
  points of the twists (by `fixedPointsContinuousEquiv`).
- `IsPlaceFactorStableMatching D ha hreg q u mG mG' φ f`: for a place `u` of `E` above `q`,
  `IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`) for the twist
  `placeFactorTwist D u`, the point `1 ⊗ a`, the inclusion of `U_u`, the measures `mG`, `mG'` and
  the functions `φ`, `f`, for every point `y₀` of the fibre `{y | y σ_u(y)⁻¹ = 1 ⊗ a}`, all
  representatives `rD` of its twisted classes, all representatives `rU` of the conjugacy classes of
  the points of `U_u` conjugate to `1 ⊗ a` in `(E_u ⊗_E A)ˣ`, and all conjugating elements `gU`.

## Results

General lemmas, for a family of groups `G i` and endomorphisms `θ i` with product twist
`piTwist θ`:

- `involutive_of_piTwist`, `fix_of_piTwist`, `commute_of_pi_commute`: an involutive product
  twist has involutive factors, a fixed point fixed components, and if the elements commuting with
  `p` commute with each other, the same holds for `p i` in each factor.
- `continuous_of_continuous_piTwist`: a continuous product twist of topological groups has
  continuous factors. `isEmbedding_mulSingle`, `t2Space_factor`, `secondCountableTopology_factor`,
  `locallyCompactSpace_factor`: a factor of a Hausdorff (second countable, locally compact
  Hausdorff) product of topological groups is Hausdorff (second countable, locally compact).
- `nonempty_conjugacyRepresentatives_of_cover c hc`: if finitely many points `c k` of `X` meet
  every `θ`-twisted class of `X`, the twisted classes of `X` have a system of representatives.
- `nonempty_factorRepresentatives hΘ hY hy r i`: if `Θ` acts on `Π i, G i` through the `θ i`,
  `Y` is the product of sets `X i`, `Y` has a point and `r` represents the twisted classes of `Y`,
  then the twisted classes of each `X i` have a system of representatives (`Fin m` index).
- `commute_of_commute_mulEquiv e hC`: the commuting hypothesis carried along `e : G ≃* G₂`.

Place tensor lemmas (`F ⊆ K` number fields, `𝔭` a finite place of `F`):
`placeTensorEquiv_baseChange` (the decomposition `F_𝔭 ⊗_F A ≃ Π_{w ∣ 𝔭} K_w ⊗_K A` carries the
scalar extension of an involution over `F` to those of an involution over `K` with the same values)
and `placeTensorEquiv_one_tmul` (`1 ⊗ a ↦ (1 ⊗ a)_w`).

At one place `u` of `E`: `placeFactorTwist_involutive`, `placeFactorTwist_point` (for
`a ∈ D.involution.unitary` the point `1 ⊗ a` is fixed), `placeFactorTwist_unitary`,
`exists_placeFactorUnitary_eq` (the fixed points of the twist are the points of `U_u`), and
`commute_placeFactorPoint D hreg q u` (for regular `a`, the elements commuting with `1 ⊗ a`
commute with each other).

Compatibilities at the prime `q`: `placeFactorsEquiv_val` (definitional), `placeFactorsEquiv_twist`
(the twist of `G_ℚ(ℚ_q)` becomes `placeFactorTwist D u` on each factor),
`placeFactorsEquiv_point` (the point `1 ⊗ a` of `G_ℚ(ℚ_q)` becomes `1 ⊗ a` on each factor), and
the same for `placeFactorsFinEquiv` (`_apply`, `_twist`, `_point`) and
`placeFactorsUnitaryEquiv_apply` (the image of `u ∈ G₀(ℚ_q)` in the factor `i` is the `i`-th
component of its image in `G_ℚ(ℚ_q)`).

**Main theorem.** `isPlaceStableFibreMatching_of_placesAbove D ha hreg q σ mG mG' φ f h hy₀ rD rU
gU hgU`: let `a ∈ D.involution.unitary` be regular, `σ : Fin m ≃ FinitePlacesAbove E q`, and for
each `i` let `mG i`, `mG' i` be right-invariant Haar measures on `(E_{σ i} ⊗_E A)ˣ` and
`U_{σ i}`, and `φ i`, `f i` complex functions on them with
`IsPlaceFactorStableMatching D ha hreg q (σ i) (mG i) (mG' i) (φ i) (f i)`. Then, for every point
`y₀` of the fibre `placeTwistedFibre D a (.inr q)`, all representatives `rD`, `rU` and all
conjugating elements `gU`,

`IsPlaceStableFibreMatching D ha hreg (.inr q) hy₀ rD rU gU hgU
  (map eG.symm (pi mG)) (map eH.symm (pi mG'))
  (y ↦ Π_i φ i (eG y i)) (u ↦ Π_i f i (eH u i))`

with `eG = placeFactorsFinEquiv D q σ` and `eH = placeFactorsUnitaryEquiv D q σ`.

## Proofs

- `fixedPointsContinuousEquiv`: `eG` carries fixed points of `θ` to fixed points of `θ₂`, so
  `eG (j u)` lies in the range of `j₂`; the inverse is built the same way from `eG.symm`.
  Continuity in both directions follows from the embedding property of `j₂` and `j`.
- The factor lemmas evaluate product statements at `Pi.mulSingle i c`. `Pi.mulSingle i` is an
  embedding with left inverse `x ↦ x i`, and its range `⋂_{k ≠ i} {x | x k = 1}` is closed in a
  Hausdorff product, which gives local compactness.
- `nonempty_conjugacyRepresentatives_of_cover`: keep the indices `k` such that no smaller index
  is twisted conjugate to `k`, and enumerate them. Every index is conjugate to the least index of
  its class, which is kept, and two kept indices are conjugate only if they are equal.
- `nonempty_factorRepresentatives`: a point `z ∈ X i` gives `Function.update y i z ∈ Y`. Its
  representative is twisted conjugate to it, and the `i`-th component (by `isTwistedConjugate_pi_iff`,
  module `HarrisClozelProductStableMatching`) shows that the `i`-th components of the
  representatives cover `X i`.
- `placeTensorEquiv_baseChange`: induction on tensors, using `placeTensorEquiv_tmul` and
  `AlgebraInvolution.baseChange_tmul`.
- `placeFactorsEquiv_twist`: the twist of `G_ℚ(ℚ_q)` is `x ↦ τ_q(x)⁻¹` for the scalar extension
  `τ_q` of `D.rationalInvolution` (`affinePointsEquiv_divisionRationalLocalTwist`). The
  decomposition is multiplicative and carries `τ_q` to `σ_u` (`placeTensorEquiv_baseChange`).
  `placeFactorsEquiv_point` uses `coe_affinePointsEquiv_divisionRationalLocalPoint` and
  `placeTensorEquiv_one_tmul`.
- `commute_placeFactorPoint`: `commute_of_commute_divisionRationalLocalPoint` at `q`, carried
  along `placeFactorsEquiv` (`commute_of_commute_mulEquiv`) and restricted to a factor
  (`commute_of_pi_commute`).
- `placeFactorsUnitaryEquiv`: `fixedPointsContinuousEquiv` for `placeFactorsFinEquiv`, the closed
  embedding of `G₀(ℚ_q)` and the product of the inclusions of the `U_{σ i}` (`piMapHom`,
  `isEmbedding_piMapHom`, `pi_range_of_range`, `piMapHom_fixed`).
- Main theorem. The product `Π_i (E_{σ i} ⊗_E A)ˣ` is Hausdorff, second countable and locally
  compact because it is homeomorphic to `G_ℚ(ℚ_q)` (Library instances), and so are its factors.
  The factor twists are continuous because the product twist is
  `eG ∘ divisionRationalLocalTwist ∘ eG⁻¹` (`continuous_divisionRationalLocalTwist`). Each `U_{σ i}`
  is closed in `(E_{σ i} ⊗_E A)ˣ`, as the equalizer of the identity and the twist, hence locally
  compact. The point `eG y₀` lies in the product fibre (`mem_twistedNormFibre_map_iff`), and its
  components in the factor fibres (`mem_twistedNormFibre_piTwist`). The representatives `rD`, `rU`
  carried to the product (`mapFibreRepresentatives`, `mapStableRepresentatives`, module
  `HarrisClozelStableMatchingTransport`) give factor representatives by
  `nonempty_factorRepresentatives`. For the unitary side, the point of the product stable set is a
  preimage of the product point `(1 ⊗ a)_i`. The factor conjugating elements are chosen from
  membership in the stable sets. The hypothesis `h` at these data and
  `isStableFibreMatching_pi` (module `HarrisClozelProductStableMatching`) give stable matching of
  `x ↦ Π_i φ i (x i)` and `w ↦ Π_i f i (w i)` on the products. `IsStableFibreMatching.of_equiv`
  (module `HarrisClozelStableMatchingTransport`) along `eG⁻¹`, `eH⁻¹` carries it to `G_ℚ(ℚ_q)`,
  with any base point and representatives, after rewriting `(y ↦ Π_i φ i (eG y i)) ∘ eG⁻¹` as
  `x ↦ Π_i φ i (x i)`. `isPlaceStableFibreMatching_iff` (module
  `HarrisClozelAbstractStableMatching`) identifies the result with the place predicate.

## Scope

- Only finite places `.inr q` of `ℚ` are treated. Only the direction from the places of `E` to the
  prime `q` is stated, for functions and measures that are products over the places above `q`.
- No matching for specific functions is proved here: the hypothesis `h` at each place of `E` is
  an input.

## Origin

Clozel (1991, §4.3, (4.14), printed p. 125) defines stable twisted orbital integrals, and Clozel
(1991, §4.4, (4.15)(i), printed p. 125) calls local functions associated when these equal the
stable orbital integrals on the unitary group. `IsStableFibreMatching` and
`IsPlaceStableFibreMatching` model this equality. Clozel works with the places of the totally real
field; the group over `ℚ` at a prime `q` is the product of the groups at the places of `E` above
`q`. The statement that stable matching at `q` follows from stable matching at these places, for
product functions and measures, is a derived result about these predicates, which Clozel does not
state separately. The proof combines the Library's decomposition of place tensors (modules
`PlaceTensorDecomposition` and `HarrisClozelPlaceTensorTopology`) and of finite algebra unit
points (module `FiniteAlgebraUnitPointTopology`) with the product and transport results of the
modules `HarrisClozelProductStableMatching` and `HarrisClozelStableMatchingTransport`.
