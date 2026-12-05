# The centralizer Moy–Prasad isomorphism by Galois descent from `F^ur`

The descent step in the proof of Kaletha–Prasad (KP) Theorem 13.5.1 (1)
applies to the centralizer `Z = Z_G(S)` of the maximal split torus. The
theorem in this module gives `MinimalCongruentCentralizerIsomorphismStatement`
from the Galois-equivariant comparison over the maximal unramified extension
(`MinimalCongruentCentralizerUnramifiedIsomorphismStatement`) and descent of
Lie lattices along a coefficient square (`IntegralModel.LieLatticeDescentStatement`).
It applies to all centralizers in the given parahoric building data.

## Notation

`F` is a nonarchimedean local field, `K = F^ur` its maximal unramified extension
(`inertiaFixedField F`), `𝒪_K` its ring of integers (`fixedFieldIntegers F`) and
`Γ = Aut(K/F)`. `P : ParahoricBuildingData G` is a parahoric building datum of an
affine group `G` over `F`, `Z = Z_G(S)` is `P.centralizer.Z`, and
`hZ : CentralizerModelStatement` supplies the smooth models `𝒵_t` of `Z` over
`𝒪[F]` with geometrically connected fibres (`P.centralizerModel hZ t`, KP
§13.3.3).

- `Z(F)_t = P.minimalCongruentCentralizerPoints t` is the inverse image under
  `Z(F) → Z(K)` of `Z(K)_{x₀,t}`, the Moy–Prasad group at `x₀` of the
  quasi-split group `Z_K` with the minimal congruent torus filtration, where
  `x₀` is the image of the point of the building of `Z` under the chosen
  apartment lift. The torus in the upstairs filtration centralizes the
  chosen maximal `K`-split torus in `Z_K`.
- `𝔷_t = P.centralizerModelLie hZ t` denotes the Lie lattice `Lie(𝒵_t) ⊆ Lie(Z)`.

The module `Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedCases`,
which this module imports, defines in namespace
`Langlands.Geometry.Building.ParahoricBuildingData`

- `unramifiedCentralizerMoyPrasad t` is the subgroup `Z(K)_{x₀,t}` of `Z(K)`.
- `unramifiedCentralizerLie hZ t` is the additive subgroup `𝔷(K)_t` of
  `Lie(Z_K)`, the Lie lattice of the base change of `𝒵_t` to `𝒪_K`.

These are the values of the `let`-bound data `ZK` and `zK` of
`MinimalCongruentCentralizerUnramifiedIsomorphismStatement`. The group `Γ` acts on
`Z(K)` by `rationalConjugate` and on `Lie(Z_K)` by
`unramifiedGenericLieConjugate` (module
`Langlands.Geometry.Building.UnramifiedLieCosetDescent`), the action `conjLie` of
that statement.

## Statement

`MinimalCongruentCentralizerDescentStatement.{u}` names the two-premise
implication in namespace `Langlands.Geometry.Building`. The theorem proves
that implication with both hypotheses explicit.

```lean
theorem minimalCongruentCentralizerIsomorphism_of_unramified
    (hK : MinimalCongruentCentralizerUnramifiedIsomorphismStatement.{u})
    (hL : IntegralModel.LieLatticeDescentStatement.{u}) :
    MinimalCongruentCentralizerIsomorphismStatement.{u}
```

So, given both hypotheses, for every `P`, every `hZ` and every `0 < r ≤ s`
satisfying one of the three alternatives of KP §13.5 (`MoyPrasadAlternative`),
there is a surjective homomorphism `Z(F)_r → 𝔷_r / 𝔷_s` with kernel `Z(F)_s`
(`HasMoyPrasadQuotientIso`).

## Auxiliary results

The lemmas in `Langlands.GroupScheme.IntegralModel` apply to models `M`, `N`
of `G` over `𝒪[F]`.

- `baseChangeUnramified_lieLattice_le_of_unramified` shows that if `M` is smooth
  and `M(𝒪_K) ⊆ N(𝒪_K)`, then `Lie(M_{𝒪_K}) ⊆ Lie(N_{𝒪_K})`. This is the `𝒪_K`
  form of the Library's `lieLattice_le_of_unramified`. By the morphism extension
  criterion of KP Corollary 2.10.10, the identity of `G` extends to a
  homomorphism `M → N` (`unramifiedSmoothHomExtension`). Its base change to
  `𝒪_K` maps the Lie lattice of `M_{𝒪_K}` into that of `N_{𝒪_K}`.
- `baseChangeMap_mem_baseChangeUnramified_lieLattice_iff_of_descent` shows
  that `X ∈ Lie(G)` lies in `Lie(M)` if and only if its base change lies in
  `Lie(M_{𝒪_K})`. One direction is `LieLatticeDescentStatement` applied
  to the square `𝒪[F] → 𝒪_K → K`, `𝒪[F] → F → K`, whose intersection
  hypothesis `𝒪_K ∩ F = 𝒪[F]` is the Library's
  `unramifiedIntegerRange_intersection`; the other is the Library's
  `baseChangeMap_mem_lieLattice`.

In `Langlands.Geometry.Building`, the lemma
`hasMoyPrasadQuotientIso_comap_of_fixedQuotientRepresentatives` specializes
`hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives` to the case where
`φ` has target `g₁ / g₂` and `q` is the quotient map.
[Moy–Prasad quotient descent](MoyPrasadQuotientDescent.md)

The lemmas in `Langlands.Geometry.Building.ParahoricBuildingData` concern
the groups and lattices at each depth.

- `centralizer_locallyOfFiniteType` shows that `Z` is locally of finite type over `F`,
  as a closed subgroup of the smooth group `G`.
- `minimalCongruentCentralizerPoints_eq_comap` expresses the definition of
  `Z(F)_t` as the inverse image of `Z(K)_{x₀,t}`.
- `unramifiedCentralizerMoyPrasad_antitone` gives `Z(K)_{x₀,s} ⊆ Z(K)_{x₀,r}` for
  `r ≤ s`, by the Library's `BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone`.
- `centralizerModel_unramifiedIntegralPoints` identifies
  `𝒵_t(𝒪_K) = Z(K)_{x₀,t}`.
- `centralizerModelLie_eq_comap` uses `LieLatticeDescentStatement` to identify
  `𝔷_t` with the inverse image of `𝔷(K)_t` under `Lie(Z) → Lie(Z_K)`.
- `unramifiedCentralizerLie_antitone` gives `𝔷(K)_s ⊆ 𝔷(K)_r` for `r ≤ s`.
  The order of integral points gives the order of Lie lattices by
  `baseChangeUnramified_lieLattice_le_of_unramified` for the smooth model `𝒵_s`.
- `centralizerModel_connectedSpace_specialFibre` shows that the special fibre
  of `𝒵_t` is connected, as `𝒵_t` has geometrically connected fibres.
- `exists_mem_unramifiedCentralizerMoyPrasad_mul_mem_range` gives the rational
  coset representative consequence of KP Lemma 8.1.4. If `g ∈ Z(K)` and
  `g⁻¹ σ(g) ∈ Z(K)_{x₀,s}` for every `σ ∈ Γ`, then `g h` lies in the image of
  `Z(F) → Z(K)` for some `h ∈ Z(K)_{x₀,s}`. This is
  `IntegralModel.exists_mem_baseChangeUnramified_integralPoints_mul_mem_range`
  (module `Langlands.GroupScheme.UnramifiedIntegralCosetDescentRational`) for the
  smooth model `𝒵_s`, whose special fibre is connected.
- `exists_mem_unramifiedCentralizerLie_add_mem_range` gives the Lie coset
  representative. If `X ∈ Lie(Z_K)` and `σ X - X ∈ 𝔷(K)_s` for every `σ ∈ Γ`,
  then `X + Y` is the base change of an element of `Lie(Z)` for some
  `Y ∈ 𝔷(K)_s`. This is
  `IntegralModel.exists_mem_baseChangeUnramified_lieLattice_add_eq_baseChangeMap`
  (module `Langlands.Geometry.Building.UnramifiedLieCosetDescent`) for `𝒵_s`.
- `exists_unramifiedCentralizerQuotientHom` gives the conclusion of
  `MinimalCongruentCentralizerUnramifiedIsomorphismStatement` for `P`, `hZ`,
  `r` and `s`. It expresses the surjective `Γ`-equivariant homomorphism
  `φ : Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s` with kernel `Z(K)_{x₀,s}` using
  `unramifiedCentralizerMoyPrasad`, `unramifiedCentralizerLie` and
  `unramifiedGenericLieConjugate`.

## Proof of the main theorem

KP descend the `Γ`-equivariant isomorphism of the full Moy–Prasad quotients
by taking `Γ`-fixed points. Identifying those fixed points with the
quotients over `F` follows from vanishing of the first cohomology of the
lower group and Lie terms. The Lean proof uses the corresponding fixed
representative properties for the centralizer. The group correction uses
the smooth depth-`s` model with connected special fibre. The Lie correction
uses the additive coset theorem on its depth-`s` Lie lattice.

1. Rewrite `Z(F)_r`, `Z(F)_s` as inverse images of `Z(K)_{x₀,r}`,
   `Z(K)_{x₀,s}` under `Z(F) → Z(K)` (`minimalCongruentCentralizerPoints_eq_comap`)
   and `𝔷_r`, `𝔷_s` as inverse images of `𝔷(K)_r`, `𝔷(K)_s` under
   `Lie(Z) → Lie(Z_K)` (`centralizerModelLie_eq_comap`, which uses `hL`).
2. Take `φ` from `exists_unramifiedCentralizerQuotientHom` (which uses `hK`).
3. Apply `hasMoyPrasadQuotientIso_comap_of_fixedQuotientRepresentatives` with the
   actions `rationalConjugate` and `unramifiedGenericLieConjugate`, the base
   change maps `rationalExtend` and `GenericLie.baseChangeMap`, whose values are
   fixed (`rationalConjugate_rationalExtend` and
   `unramifiedGenericLieConjugate_baseChangeMap`), the two order statements
   `unramifiedCentralizerMoyPrasad_antitone` and
   `unramifiedCentralizerLie_antitone`, and the two coset statements
   `exists_mem_unramifiedCentralizerMoyPrasad_mul_mem_range` and
   `exists_mem_unramifiedCentralizerLie_add_mem_range`.

## Implementation notes

`MinimalCongruentCentralizerUnramifiedIsomorphismStatement` writes its data as
`let`-bound terms in the base change of `Z` to `inertiaFixedField F`, and its
elaborated body contains proofs abstracted into auxiliary lemmas. Matching terms
elaborated in this module against that body makes Lean unfold the base change
and the definition of the minimal congruent filtration, which is expensive. The
module therefore restates the statement once, in
`exists_unramifiedCentralizerQuotientHom`, through the definitions
`unramifiedCentralizerMoyPrasad` and `unramifiedCentralizerLie`, and states all
other lemmas with these definitions. That restatement is checked with
`backward.isDefEq.respectTransparency` (and its `.types` variant) set to `true`,
Lean's default, while the module sets both options to `false` as the modules it
builds on do. It and `unramifiedCentralizerMoyPrasad_antitone` each carry
`set_option maxHeartbeats 400000`.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
  See the proof of Theorem 13.5.1, printed pp. 475–476 (PDF pp. 506–507),
  for descent of the equivariant comparison. Corollary 2.10.10, printed
  p. 124 (PDF p. 155), provides the morphism extension criterion, and
  Lemma 8.1.4, printed p. 285 (PDF p. 316), provides the integral
  cohomology input.
- Kaletha–Prasad, *Corrections and additions to Bruhat–Tits Theory:
  A New Approach* (1 November 2024), registered as `kaletha-prasad-2024-corrections`,
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
  PDF p. 37 uses the separable closure of the residue field in Lemma 8.1.4.
