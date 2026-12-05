# Transporter naturality of the de Rham description of complexified Betti cohomology

The module `Langlands.Shimura.PEL.HarrisTaylorCMDeRhamNaturality` shows that the isomorphism
`cmHarrisComplexBettiDeRhamEquiv` of `HarrisTaylorCMDeRhamBetti` is natural for the transporters
between small levels, on the tower of single adelic double quotients
`Sh_U(ℂ) = cmHarrisComplexPoints D C U`. Harris and Taylor describe the complex points of the
moduli scheme as a disjoint union of `#ker¹(ℚ, G)` copies of this quotient (§III.1, printed
p. 92); the module works on one such quotient. That isomorphism identifies complexified Betti
cohomology of `Sh_U(ℂ)` with the cohomology of global equivariant smooth forms on the ball
cover. All declarations are in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

Throughout, `b : V ⟶ U` is a transporter of small levels and `a` is its ordinary element
`((cmHarrisInverseOppositeLevel D).map b).element`, an element of `G(𝔸_f)` with
`a⁻¹ K_f(V) a ⊆ K_f(U)`. The map `(cmHarrisComplexPointTower D C).map b : Sh_V(ℂ) → Sh_U(ℂ)`
is `[x, g] ↦ [x, g a]` (`cmHarrisComplexProjection_transportLift`). As in
`HarrisTaylorCMDeRhamCover`, `hpos` says that every real multiplier is positive.

## The lift to the ball covers

- `continuous_mul_transporterElement`: right multiplication by `a` on `G(𝔸_f)` is continuous.
- `prodMap_comp_cmHarrisBallProjection`: the map `(z, g) ↦ (z, g a)` of ball covers
  (`SmoothFormComplex.prodMap`) followed by the projection at level `U` is the projection at
  level `V` followed by the transporter map.
- `cmHarrisCoverLabelTransport D b (γ, k) = (γ, a⁻¹ k a)` sends labels of the ball cover at level
  `V` to labels at level `U`. `actRT_cmHarrisCoverLabelTransport` says that it is compatible with
  the action on `G(𝔸_f)`: if `t₂ = γ t₁ k⁻¹`, then `t₂ a = γ (t₁ a) (a⁻¹ k a)⁻¹`.
  `cmHarrisCover_hlab` records that the ball transformation and the coefficient `ρF γ` are
  unchanged.

## Pullbacks

For a complex normed space `Vc` with `ρF : G(ℚ) →* (Vc →L[ℂ] Vc)`:

- `cmHarrisFormComplexPullback D C b hpos ρF` is the cochain map
  `cmHarrisFormComplex U ⟶ σ_*(cmHarrisFormComplex V)` given by `SmoothFormComplex.formComplexPullback`.
  Here `σ_*` is the degreewise direct image along the transporter map.
- `cmHarrisLocallyConstantSheafPullback` is the corresponding map of equivariant locally
  constant functions (`SmoothFormComplex.locallyConstantSheafPullback`), and
  `cmHarrisFormResolution_comp_pullback` says that the pullback of forms lies over it
  (`SmoothFormComplex.resolution_comp_formComplexPullback`).

For the representation `ρ` of `G_K` on `W`:

- `cmHarrisBallLocalSystemPullback D C b hpos ρ` is the pullback of the ball model
  `cmHarrisBallLocalSystem` of the Betti sheaf, by `LocalSectionDescent.pullbackHom`.
- `cmHarrisBallLocalSystemIso_hom_pushforwardMap`: under `cmHarrisBallLocalSystemIso`, the ball
  pullback is the Library's transporter map `cmHarrisLocalSystemPushforwardMap D C ρ b`. That map
  is defined through sheafification, so the proof works on presheaves. It uses
  `cmHarrisLocalSystemPushforwardMap_fac` and the fact that transporting sections to the ball
  model commutes with precomposition by `(x, g) ↦ (x, g a)`.

## Naturality

Let `ℂ` be a `K`-algebra and `ρF = cmHarrisComplexCoefficientAction D ρ`.

- `cmHarrisBallInclusion_pullback`: the inclusion `cmHarrisBallInclusion` commutes with the two
  pullbacks.
- `cmHarrisComplexBettiDeRhamEquiv_naturality`: for a division algebra
  (`hdiv : ∀ a : A, a ≠ 0 → IsUnit a`) and every `n`, consider
  `ℂ ⊗[K] cmHarrisBettiPullback D C ρ b n` followed by `cmHarrisComplexBettiDeRhamEquiv` at
  level `V`. It equals `cmHarrisComplexBettiDeRhamEquiv` at level `U` followed by the map
  induced on the cohomology of global sections by `cmHarrisFormComplexPullback`. Global sections
  of the cochain map are `TopologicalDerivedSections.sectionsPushforwardMap`.
  `cmHarrisBettiPullback` is the transporter map of the Library's Betti level presheaf
  `cmHarrisBettiLevelCohomology`.

The proof combines `CompactScalarExtensionNaturality.baseChangeMap_naturality` with the
naturality of cohomology pullback in the coefficients
(`cohomologyPushforwardMap_naturality_left` and `_right`) and the compatibility
`cmHarrisBallLocalSystemIso_hom_pushforwardMap`. It needs compactness and the Hausdorff property
of both levels and the de Rham resolutions at both levels. All of these follow from `hdiv`. The
declaration sets `maxHeartbeats` to `1000000` because elaborating the composite maps is slow.

## Scope and provenance

The module assumes `hpos`, and the naturality theorem assumes that `A` is a division algebra. It
does not identify the global sections of the de Rham complexes with relative Lie algebra
cochains, so it says nothing yet about Hecke operators on automorphic forms.

This is the functoriality of the de Rham isomorphism for the maps `Sh_V(ℂ) → Sh_U(ℂ)` given by
right translation on the single adelic double quotients `cmHarrisComplexPoints`. Each is one copy
in the uniformization of Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), §III.1, printed p. 92, where the complex points of the PEL moduli scheme are a
disjoint union of `#ker¹(ℚ, G)` copies. The Library's indexed uniformization,
`CMHarrisComplexUniformization.homeomorph`, is not used here.
The module derives it from the modules named above and the Library's description of the Betti
transporter maps (`HarrisTaylorCMBettiTransport`).
