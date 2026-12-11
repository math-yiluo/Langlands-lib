# Stable matching on a twisted norm fibre for abstract local data

The module `Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching` restates the local stable
matching predicate `IsPlaceStableFibreMatching` (module `HarrisClozelPlaceStableFibreMatching`) for
abstract data: a group `G` with an involutive endomorphism `θ`, a point `p`, and an embedding
`j : H → G` onto the `θ`-fixed points. The new predicate is `IsStableFibreMatching`. The module
proves that the place predicate is this predicate for the local data at a place of `ℚ`
(`isPlaceStableFibreMatching_iff`). It also proves that, for a continuous `θ` on a locally compact
second countable Hausdorff group `G`, the predicate does not depend on the base point of the fibre
or on the systems of representatives (`IsStableFibreMatching.of_representatives`).

## Setting

- `θ : G →* G` with `hθ : ∀ c, θ (θ c) = c`, and a point `p` with `hp : θ p = p`.
- `hC : ∀ c d, Commute c p → Commute d p → Commute c d`: the elements of `G` commuting with `p`
  commute with each other.
- `j : H →* G` with `hj : IsEmbedding j`, `hrange : ∀ c, θ c = c → ∃ u, j u = c`, and
  `hjθ : ∀ u, θ (j u) = j u`. So `j` is a topological embedding onto the `θ`-fixed points.
- `ConjugacyRepresentatives twist X` (module `KottwitzStableOrbitalMatching`) is a finite family
  `rep : Fin count → X`. Every point of `X` is `twist`-conjugate in the whole group to some `rep i`
  (`covers`), and distinct indices give points that are not `twist`-conjugate (`distinct`). For the
  twist `MonoidHom.id H` this is ordinary conjugacy. Then `twistedCentralizer (MonoidHom.id H) u` is
  the centralizer of `u`, and `twistedOrbitalIntegral (MonoidHom.id H)` is the ordinary orbital
  integral.
- `twistedConj θ g x = g⁻¹ x θ(g)` and `IsTwistedConjugate ⊤ θ x y` (module
  `TraceFormula.TwistedOrbital`) says `g⁻¹ x θ(g) = y` for some `g ∈ G`.
- `fibreCentralizerConjEquiv hθ hp hC hy hj hrange hjθ hy'` (module
  `HarrisClozelPlaceFibreCentralizers`) applies when `y θ(y) = p` and `j(y') = g⁻¹ p g`. It is the
  isomorphism of topological groups from the twisted centralizer of `y` to the centralizer of `y'`
  with `j(e(c)) = g⁻¹ c g` (`fibreCentralizerConjEquiv_apply`).
- `transportOrbitSubgroupMeasure h m` (module `HarrisClozelSignOrbitalAverage`) carries a measure on
  a subgroup `K` to a subgroup `K'` along `h : K' = K`. `transportOrbitQuotientMeasure` (module
  `HarrisClozelSignOrbitalProduct`) does the same for measures on `LeftQuotient K`.
- `IsCompatible K mG mK ν` (module `Analysis.Local.QuotientMeasure`) says that the quotient measure
  `ν` on `LeftQuotient K` is compatible with `mG` on `G` and the right-invariant measure `mK` on
  `K`.

## Definitions

- `twistedNormFibre θ p = {y ∈ G | y θ(y) = p}`.
- `conjugateStableSet j p = {u ∈ H | j(u) = g⁻¹ p g for some g ∈ G}`.
- `IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU mG mG' φ f` takes the following
  data:
  - `hy₀ : y₀ ∈ twistedNormFibre θ p`;
  - `rD : ConjugacyRepresentatives θ (twistedNormFibre θ p)`;
  - `rU : ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)`;
  - `gU : Fin rU.count → G` with `hgU l : j(rU.rep l) = (gU l)⁻¹ p (gU l)`;
  - measures `mG` on `G` and `mG'` on `H`, and functions `φ : G → ℂ` and `f : H → ℂ`.

  The predicate holds when the following is true. Let `mC` be any right-invariant Haar measure on
  the twisted centralizer `C` of `y₀`. Let `ν k` be measures on the quotients by the twisted
  centralizers of `rD.rep k`, each compatible with `mG` and with `mC` carried to that twisted
  centralizer (which equals `C` by `twistedCentralizer_eq_of_mem_twistedNormFibre`). Let `ν' l` be
  measures on the quotients by the centralizers of `rU.rep l`, each compatible with `mG'` and with
  the image of `mC` under `fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ (hgU l)`. Then

  `∑ k, TO_θ(rD.rep k, ν k, φ) = ∑ l, O(rU.rep l, ν' l, f)`.

- Two local instances, `instIsMulRightInvariantTransportAbstract` and
  `instIsHaarMeasureTransportAbstract`, restate the Library theorems
  `transportOrbitSubgroupMeasure_isMulRightInvariant` and
  `transportOrbitSubgroupMeasure_isHaarMeasure` (module `HarrisClozelFibreConjugation`) as
  instances. The Library instance `QuotientIntegration.isMulRightInvariant_map` (images under
  isomorphisms of topological groups stay right invariant) is made a local instance. These let the
  compatibility conditions be stated.

## Results

- `twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC hy hy₀`: all points of
  `twistedNormFibre θ p` have the same twisted centralizer.
- `commute_of_twistedConj_mem_twistedNormFibre hθ hx hgx`: if `x` and `g⁻¹ x θ(g)` both lie in
  `twistedNormFibre θ p`, then `g` commutes with `p`.
- `sum_eq_sum_of_conjugacyRepresentatives r r' F F' hF`: let `r`, `r'` be two systems of
  representatives of the twisted classes of a set `X`, and `F`, `F'` complex functions on their
  index sets with `F k = F' k'` whenever `r.rep k` and `r'.rep k'` are twisted conjugate. Then
  `∑ k, F k = ∑ k', F' k'`.
- `transportOrbitSubgroupMeasure_trans_abs h₁ h₂ m`: carrying a measure along `h₂` and then `h₁` is
  carrying it along `h₁.trans h₂`.
- `exists_isCompatible_conj_id g hx mG' μz νz hνz ψ hψ μx hμx`: let `mG'` be left invariant,
  `x = g⁻¹ z g` in `H`, `νz` compatible with `mG'` and a right-invariant `μz` on the centralizer
  of `z`, and `ψ` a map from the centralizer of `z` to that of `x` with `ψ(c) = g⁻¹ c g`. If
  `μx` is right invariant and equals the image of `μz` under `ψ`, then some quotient measure `νx`
  for the centralizer of `x` is compatible with `mG'` and `μx`, and
  `O(x, νx, f) = O(z, νz, f)` for every `f : H → ℂ`.
- `isCompatible_of_measure_eq h hc`: compatibility with a subgroup measure `m₁` gives
  compatibility with any equal measure `m₂` (with its own right invariance instance).
- `regular_of_isClosed_subgroup hK m`: for `G` locally compact, second countable and Hausdorff, a
  Haar measure on a closed subgroup `K` is regular.
- `IsStableFibreMatching.of_representatives hθc h hy₁ rD' rU' gU' hgU'`: let `G` be locally
  compact, second countable and Hausdorff, `θ` continuous, and `mG`, `mG'` left invariant. If
  `IsStableFibreMatching ... hy₀ rD rU gU hgU mG mG' φ f` holds, then
  `IsStableFibreMatching ... hy₁ rD' rU' gU' hgU' mG mG' φ f` holds for every other fibre point
  `y₁`, all systems of representatives `rD'`, `rU'` and all conjugators `gU'` with
  `hgU' l : j(rU'.rep l) = (gU' l)⁻¹ p (gU' l)`.
- `isPlaceStableFibreMatching_iff D ha hreg v hy₀ rD rU gU hgU mG mG' φ f`: at a place `v` of
  `ℚ`, `IsPlaceStableFibreMatching D ha hreg v hy₀ rD rU gU hgU mG mG' φ f` holds exactly when
  `IsStableFibreMatching` holds for `θ = divisionRationalLocalTwist D v`,
  `p = divisionRationalLocalPoint D v a` and `j` the map of `G₀(ℚ_v)` into `G_ℚ(ℚ_v)`, with the
  Library proofs `divisionRationalLocalTwist_twist`, `divisionRationalLocalTwist_localPoint`,
  `commute_of_commute_divisionRationalLocalPoint`, `isClosedEmbedding_affinePointsTarget`,
  `exists_unitaryDivisionInclusion_eq_of_twist` and
  `divisionRationalLocalTwist_unitaryDivisionInclusion` as the hypotheses. Here
  `D : CentralSimpleUnitaryData E F A n`, `a ∈ D.involution.unitary` and
  `JacquetLanglands.IsRegular F A a`, as in `HarrisClozelPlaceStableFibreMatching`.

## Proofs

- The same-centralizer theorem compares both sides through
  `mem_twistedCentralizer_iff_of_centralizer_comm` (module `HarrisClozelPlaceFibreCentralizers`):
  for a fibre point, `c` lies in its twisted centralizer exactly when `θ(c) = c` and `c` commutes
  with `p`.
- For `commute_of_twistedConj_mem_twistedNormFibre`, the norm of `g⁻¹ x θ(g)` is
  `g⁻¹ x θ(x) g = g⁻¹ p g` because `θ` is involutive. It equals `p`, so `g` commutes with `p`.
- `sum_eq_sum_of_conjugacyRepresentatives` chooses for each index of `r` the index of `r'` with a
  twisted conjugate representative and conversely. By `distinct` these maps are inverse to each
  other. The sums agree by `Fintype.sum_equiv`.
- `exists_isCompatible_conj_id` substitutes `x = g⁻¹ z g` and `ψ = twistedCentralizerConj`. It then
  uses the Library theorems `isCompatible_twistedQuotientConj` and
  `twistedOrbitalIntegral_twistedQuotientConj` (module `TraceFormula.TwistedOrbitalConjugation`).
- `regular_of_isClosed_subgroup`: the closed subgroup is locally compact and second countable, so
  it is σ-compact and metrizable. Mathlib's
  `Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure` applies.
- `IsStableFibreMatching.of_representatives`. Fix the new data `mC'`, `ν'`, `ν''`. Let `mC` be
  `mC'` carried to the twisted centralizer of `y₀` (the twisted centralizers agree on the fibre).
  - Division side. For each `k`, choose `k' = eD k` and `g` with `g⁻¹ rD'.rep k' θ(g) = rD.rep k`.
    Let `ν k` be `ν' k'` carried to the twisted centralizer of `rD.rep k`. It is compatible with
    `mG` and the carried `mC` by `isCompatible_transportOrbitMeasures` (module
    `HarrisClozelFibreConjugation`) and `transportOrbitSubgroupMeasure_trans_abs`. By
    `commute_of_twistedConj_mem_twistedNormFibre` and `hC`, `g` commutes with the twisted
    centralizer. The Library theorem `twistedOrbitalIntegral_eq_of_twistedConj_eq` (module
    `HarrisClozelStableFibreClasses`) then gives
    `TO_θ(rD.rep k, ν k, φ) = TO_θ(rD'.rep k', ν' k', φ)`. Its regularity hypothesis comes from
    `regular_of_isClosed_subgroup` and the Library theorem `isClosed_twistedCentralizer`.
  - Unitary side. For each `l`, choose `l' = eU l` and `u ∈ H` with `u⁻¹ rU'.rep l' u = rU.rep l`.
    Let `ψ(c) = u⁻¹ c u` between the centralizers. The image under `ψ` of the image of `mC'` under
    the correspondence at `rU'.rep l'` is the image of `mC` under the correspondence at
    `rU.rep l`. To see this, apply `j` and `fibreCentralizerConjEquiv_apply`. The element
    `w = gU' l' · j(u) · (gU l)⁻¹` commutes with `p`, because both `hgU l` and `hgU' l'` describe
    `j(rU.rep l)`. So by `hC`, `w` commutes with every `c` in the twisted centralizer of `y₁`, and
    `j(u)⁻¹ (gU' l')⁻¹ c (gU' l') j(u) = (gU l)⁻¹ c (gU l)`. `exists_isCompatible_conj_id` gives
    a quotient measure at `rU.rep l` with the required compatibility and orbital integral
    `O(rU'.rep l', ν'' l', f)`.
  - The hypothesis `h`, applied to `mC` and these quotient measures, gives the identity for the old
    representatives. `sum_eq_sum_of_conjugacyRepresentatives` on both sides turns it into the
    identity for the new representatives. The index found for a twisted conjugate pair equals the
    chosen one by `distinct`.
- `isPlaceStableFibreMatching_iff` holds by `Iff.rfl`. The place sets `placeTwistedFibre` and
  `placeUnitaryStableSet` unfold to `twistedNormFibre` and `conjugateStableSet`, and
  `placeFibreCentralizerEquiv` is defined as `fibreCentralizerConjEquiv` with these hypotheses.

## Scope

- `IsStableFibreMatching` is a definition. The module proves no instance of it for given
  functions.
- Independence of representatives needs `θ` continuous and `G` locally compact, second countable
  and Hausdorff, and `mG`, `mG'` left invariant. The predicate itself does not assume these.
- As for the place predicate, only the stable fibre equality at the point `p` is expressed. The
  vanishing condition for points that are not norms is not part of the predicate.

## Origin

Clozel (1991, §4.3, (4.14), printed p. 125) defines the stable twisted orbital integral as the sum
of twisted orbital integrals over the twisted classes with a given norm. Clozel (1991, §4.4,
(4.15)(i), printed p. 125) calls local functions associated when these stable twisted orbital
integrals equal the stable orbital integrals on the unitary group. `IsPlaceStableFibreMatching`
(module `HarrisClozelPlaceStableFibreMatching`) models this equality at the norm `1 ⊗ a` of a
rational regular unitary unit. Its Markdown explains how its sums relate to Clozel's stable sums.
`IsStableFibreMatching` is the same predicate with the local data of the Harris division datum
replaced by abstract data. The independence of representatives is implicit in Clozel's definition,
which sums over classes and not over chosen representatives.
