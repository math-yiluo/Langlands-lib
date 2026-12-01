# Hecke corner characters along isomorphisms of topological groups

The module `Langlands.Representation.Hecke.CornerGroupTransport` (namespace `Langlands.Hecke`)
moves spherical Hecke characters between two models of the same locally profinite group. A typical
pair is the local points of a group scheme and a matrix group, identified by a chart.

Fix the following data:

- topological groups `G` and `H` with Borel σ-algebras, and an isomorphism of topological groups
  `e : G ≃ₜ* H`;
- Haar measures `μ` on `G` and `ν` on `H` with `e` measure preserving (`MeasurePreserving e μ ν`);
- compact open subgroups `K ≤ G` and `L ≤ H` with `g ∈ K ↔ e g ∈ L` for all `g`.

The compact-open Hecke corners are the Library's `HeckeAlgebra.Corner μ K hK`: bi-`K`-invariant
test functions, under `μ`-convolution, with unit the normalized indicator of `K`.

## Declarations

- `HasCornerCharacterOn μ K hK ρ W χ`: for a representation `ρ` of `G` on `V`, a subspace
  `W ≤ V` and an algebra homomorphism `χ : Corner μ K hK →ₐ[ℂ] ℂ`, two conditions hold:
  - `W` contains a nonzero vector of the smooth part of `ρ` that is fixed by `K`;
  - for every `h` in the corner and every smooth `K`-fixed vector `x` in `W`, the corner action
    `cornerAction μ (smoothPart ρ) _ K hK h x` equals `χ h • x`.

  For `G = GL_{r+1}(F_p)` with the spherical Haar measure and subgroup, this is by definition the
  predicate `HasSphericalHeckeCharacterOn` of
  `Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement`.
- `coe_cornerAction_smoothPart`: in `V`, the corner action on a smooth fixed vector is the
  Library's algebraic integral of the orbit integrand `g ↦ h(g) • ρ(g) x`, mapped into `V`.
- `HasCornerCharacterOn.of_injective`: an injective local intertwiner with range in `W` pulls the
  character on `W` back to the source representation if the source has a nonzero smooth
  `K`-fixed vector. The map on smooth `K`-fixed vectors is injective and intertwines the corner
  action by `cornerAction_intertwiner`, so the scalar action on the image determines it on the
  source.
- `corner_mul_comm_of_chart`: given commutativity in the target corner, lift both factors along
  the Library's algebra equivalence `cornerCoordinateEquiv e μ ν K L hK hL _ he :
  Corner ν L hL ≃ₐ[ℂ] Corner μ K hK` (module
  `Langlands.Representation.Hecke.CornerCoordinateTransport`), which is pullback along `e`
  (`cornerCoordinateEquiv_apply : (cornerCoordinateEquiv … f) x = f (e x)`), and apply
  multiplicativity to obtain commutativity in the source.
- `fixedVectors_comp_symm`: the `L`-fixed vectors of `ρ ∘ e⁻¹` are the `K`-fixed vectors of
  `ρ`.
- `fixedVectorsCompSymm`, `coe_fixedVectorsCompSymm` and `exists_fixedVectorsCompSymm_eq`
  identify the smooth `K`-fixed vectors of `ρ` with the smooth `L`-fixed vectors of `ρ ∘ e⁻¹`. The identification is the identity
  on vectors of `V`, and every vector on the `ρ ∘ e⁻¹` side arises from one on the `ρ` side.
- `coe_cornerAction_comp_symm`: for `h` in the corner of `(ν, L)` and a smooth `K`-fixed vector
  `x` of `ρ`, the corner action of `h` on `x` for `ρ ∘ e⁻¹` equals the corner action of
  `cornerCoordinateEquiv … h` on `x` for `ρ`.
- `HasCornerCharacterOn.comp_symm`: if `HasCornerCharacterOn μ K hK ρ W χ`, then
  `HasCornerCharacterOn ν L hL (ρ ∘ e⁻¹) W (χ ∘ cornerCoordinateEquiv …)`.

## Proofs

**Corner homomorphism.** The membership hypothesis is passed to `cornerCoordinateEquiv` in the
form `e g ∈ L ↔ g ∈ K`. Since `cornerCoordinateEquiv` is surjective and multiplicative,
commutativity of `Corner ν L hL` gives commutativity of `Corner μ K hK`.

**Fixed vectors.** The Library's `Langlands.fixedVectors_comp_mulEquiv` (module
`Langlands.Representation.CuspidalSupport.GroupTransport`), applied to `e⁻¹` and `L`, identifies
the `L`-fixed vectors of `ρ ∘ e⁻¹` with the fixed vectors of `ρ` for the preimage of `L` under
`e`. The hypothesis `g ∈ K ↔ e g ∈ L` identifies that preimage with `K`. Both directions of the
identification use this equality. Smoothness is unchanged in both directions by the Library's
`Langlands.isSmoothVector_comp_continuousMulEquiv_iff` (module
`Langlands.Representation.Smooth.Transfer.GroupEquivalence`) applied to `e⁻¹`.

**Corner action.** By `coe_cornerAction_smoothPart`, both corner actions are algebraic integrals
of simple functions with values in `V`. The integrand for `ρ ∘ e⁻¹` and `h`, composed with `e`,
is pointwise `g ↦ h(e g) • ρ(g) x`, which is the integrand for `ρ` and
`cornerCoordinateEquiv … h` (`f ↦ f ∘ e`). The
Library's change of variables `AlgebraicIntegral.integral_comp_measurePreserving` identifies the
two integrals.

**Characters.** The nonzero fixed vector of `W` is carried over by `fixedVectorsCompSymm`. Every
smooth `L`-fixed vector of `ρ ∘ e⁻¹` in `W` comes from a smooth `K`-fixed vector `x` of `ρ`. On it,
`h` acts as `cornerCoordinateEquiv … h` acts on `x`, that is, by `χ (cornerCoordinateEquiv … h)`.
