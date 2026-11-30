# The density of a semistandard orbit under the contragredient and ambient twists

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitDensitySymmetry`.

`SourceForm.orbitDensity hG model r π C hC mu hsq q` (`RationalSemistandardGlobalForm`) is the
Plancherel density on the unitary unramified orbit of a discrete series `π` of the literal Levi
`levi t` of a semistandard index `t`. It is the Plancherel weight of the pullback of `π` to the
dynamic Levi of the cocharacter `r.cocharacter`, computed from the analytic continuations and
regularity data carried by the packet data `q : OrbitPacketData r π`, in the compact picture of
`q.compact`; at `π ⊗ z` it is the weight at the restriction `characterRestrict model r z`
(`orbitPlancherelWeight_orbitMap`). This module proves, on one orbit, the two density identities
that the orbit comparisons of `ProperOrbitSymmetryStatement` (for Waldspurger (2003),
Remarque VIII.2.2) require: invariance under twisting by an ambient unitary unramified
character, and the identity between the densities of an orbit and of its contragredient orbit.
It also shows that a special-vertex compact satisfies the splitting hypothesis that the second
identity needs.

## Twists of pullbacks

`Langlands.Plancherel.twistEquivPullback`: for a topological group isomorphism `e : H ≃ M`, an
equivalence `B ⊗ ψ ≅ C` of representations of `M` gives `(B ∘ e) ⊗ τ ≅ C ∘ e` when
`τ = ψ ∘ e`; the underlying linear equivalence is the same.

## Compact splitting at a special vertex

`specialVertexCompact_parabolic_split`, `specialVertexCompact_oppositeParabolic_split`: let
`K` be the fixer of a special vertex in the sense of `WeakExpansion.IsSpecialVertexCompact`,
for a maximal split torus `i` and a generic cocharacter `ν`. For every cocharacter `ξ` of the
torus, `K` is stable under the Levi projection of the dynamic parabolic of `ξ ≫ i`, and under
that of its opposite. The special-vertex data give Weyl representatives in `K` and the
factorization of `K` along the standard parabolics, so `mul_mem_iff_of_weylRepresentatives`
(`BruhatTits.SpecialCompact.SemistandardParabolicSplitting`) gives `m u ∈ K ↔ m ∈ K ∧ u ∈ K`
for `m` in the Levi and `u` in the radical, and `semidirect_compact_split_iff` turns this into
stability under the Levi projection. The opposite parabolic of `ξ` is the parabolic of `-ξ`
(`Dynamic.centralizer_groupHom_neg`, `groupHom_neg_comp_eq_oppositeCocharacter`).

## Ambient twists

- `SourceForm.ambientCharacterRestrict model χ0` is the restriction of a unitary unramified
  character `χ0` of `G(F)` to the literal Levi, as a unitary unramified character of `levi t`;
  `ambientCharacterRestrict_apply` evaluates it.
- `SourceForm.orbitDensity_ambient`: the density at `π ⊗ (z · χ0|)` equals the density at
  `π ⊗ z`. The restriction of `χ0|` to the parameter of the dynamic Levi is the restricted
  ambient parameter of `χ0` (`DynamicOppositeAmbientTwist.restrictedAmbientParameter`), and
  `plancherelWeight_ambient` (`PlancherelWeightSymmetry`) applies.

## The contragredient

`SourceForm.orbitDensity_contragredient`: let `mu` be inversion invariant, `π'` a discrete
series of `levi t` and `s` a unitary unramified character with `s • [π'] = [π]^∨` on classes,
and let the packet data `q` of `π` and `q'` of `π'` use the same compact, stable under the Levi
projections of the dynamic parabolic and its opposite. Then the density of `π'` at
`π' ⊗ z⁻¹ s` equals the density of `π` at `π ⊗ z`.

The proof:

1. From the equality of classes, `π' ⊗ s ≅ π^∨` on `levi t`. Pulling back along the
   identification `r.literalLeviHomeomorph` of the dynamic Levi with `levi t`
   (`twistEquivPullback`, `contragredientPullbackIso`) gives `π'_dyn ⊗ τ ≅ (π_dyn)^∨`, where
   `τ` is the transported parameter of `s`.
2. `r.leviNormalization` shows that `π_dyn` is irreducible and square integrable modulo a
   central subgroup of the dynamic Levi. Hence it is admissible, carries an invariant positive
   definite form (`squareIntegrableCentralSubgroupForm`, the dynamic Levi being unimodular), and
   its smooth contragredient is irreducible
   (`SmoothRep.isIrreducible_contragredient_iff`) and square integrable.
3. The contragredient gets continuation data and convergence sets from
   `actualOppositeFullDomainContinuation_of_isHaarMeasure`, and an open irreducibility locus
   from `DynamicCommonLeviIrreducibility.hasOpenIrreducibilityLocus`. No regularity of the
   inverse of its canonical scalar is needed.
4. The common compact of `q` and `q'` is substituted, and both densities are written as
   Plancherel weights. `plancherelWeight_contragredient_twist` then gives the weight of `π'` at
   `τ · (z⁻¹)|` as the weight of `π` at `z|`.

The module adds local instances: local compactness and second countability of the dynamic
Levi, and the scheme instances of the Levi model.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333. Remarque VIII.2.2 states the
density identity `μ(ω ⊗ χ) = μ(ω)` for `χ ∈ Im X(G)` and derives its three equalities "from the
definitions"; the contragredient identity proved here is the density part of the contragredient
comparison in that derivation, with `j(ω̌ ⊗ z⁻¹) = j(ω ⊗ z)` of IV.3 (2). The compact is the
special maximal compact subgroup of I.1.
