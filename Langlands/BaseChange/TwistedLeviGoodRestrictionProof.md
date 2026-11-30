# Restriction of good twisted trace forms to a block Levi

`twistedLeviGoodRestriction` proves
`TwistedLeviGoodRestrictionStatement` of the module
`Langlands.BaseChange.TwistedLeviPaleyWienerStatements`, with its
three universe parameters free. Let `E/F` be a cyclic extension of a
characteristic-zero nonarchimedean local field with automorphism
`σ`. Let `C` refine `B`, let `μ` and `ν` be Haar measures on
`M_B` and `M_C`, and let `CT` be a linear map of Schwartz–Bruhat
spaces satisfying `IsLeviInductionTransfer σ B μ C ν CT`.
If a functional `Φ` on the distributions of `M_B` is compactly
dominated and regular on induced families, then so is
`Φ ∘ CTᵀ` on the distributions of `M_C`.

Rogawski's Lemma 11.1(b) proves preservation of regularity by
transitivity of induction, which the Lean proof implements for
unnormalized smooth induction. The Lean statement uses the
compact-domination condition (i)' of Henniart–Lemaire, II.5.7,
Remarque (1). Its proof transfers vanishing of compact-open fixed
vectors along induction.

## Setting

The finite extension lemmas `LocalField.FiniteExtension.valuativeRel`
and `LocalField.FiniteExtension.isLocalField_of_isModuleTopology`
give the local field structure on `E`. The algebra map from `F`
gives characteristic zero. Each `D.Levi E` is a finite product of groups
`GL_{n_i}(E)`. It is second countable by
`LocalFieldTopology.generalLinear_secondCountableTopology`, hence
separable.

## Compact domination

The proof applies `compactlyDominatedFunctional_comp_induction` from
`Langlands.BaseChange.TwistedCharacter.CompactDomination`. That
theorem pulls a compactly dominated functional back along a linear
map `T` of distributions. Here `T` is the transpose of `CT`, the
parabolic subgroup is `relParabolic E B C` and the projection is
`relProjection E B C`. The supporting results give the required
properties.

- The coset space is compact (`compactSpace_relParabolic_quotient`).
- The projection is open (`isOpenMap_relProjection`).
- The automorphisms `leviAut σ B` and `leviAut σ C` are compatible with the parabolic
  and the projection (`leviAut_mem_relParabolic_iff`,
  `relProjection_leviAut`).

Its main hypothesis concerns an irreducible admissible `Ξ` on `M_C`
with `A : Ξ ≅ Ξ ∘ σ`. The induction of `Ξ` is admissible by
`relInduced_isAdmissible`. Irreducible representations have finite
length, so the induction has finite length by
`relInduced_finiteLength`. Finally `IsLeviInductionTransfer` maps the
twisted character of `(Ξ, A)` under `T` to that of the induction.

The compact-open level `K` witnessing domination of `Φ` gives a
compact open subgroup `J` of `M_C`. Vanishing of the `J`-fixed space
of an inducing representation implies vanishing of the `K`-fixed
space of its induction (`smoothInducedFixedVanishing`). The
`K`-fixed spaces of the irreducible subquotients also vanish.
Twisted dévissage
(`compactDomination_apply_of_finiteLength`) shows that `Φ`
vanishes on the twisted character of the finite-length induction.

The theorem asks for compact domination of `Φ` on carriers in
`Type (max v z)`, the universe of the induced carrier. The hypothesis
gives it only for carriers in `Type z`, so the private lemma
`compactlyDominatedFunctional_changeUniverse` changes the universe.
An irreducible admissible representation of the separable group
`M_B` is equivalent to one with carrier in `Type z`
(`exists_irreducible_smoothRep_equiv_of_separable`). The equivalence
transports admissibility and the twisting isomorphism
(`transportTwistingEquiv`). It also transports the vanishing of the
fixed vectors at the level of `Φ` and the twisted character
(`twistedDistribution_eq_of_equivariant`).

## Regularity

Let `D` refine `C` and let `(Ξ, A)` be an irreducible admissible
σ-pair of `M_D` with carrier in `Type z`. Then `D` refines `B`, and
the regularity of `Φ` gives a finite set `s` and coefficients `c`
for the family `Ind_{B,D}(Ξ ⊗ ψ)`. The proof shows that the same
`s` and `c` work for `Φ ∘ CTᵀ` and the family `Ind_{C,D}(Ξ ⊗ ψ)`.

Fix an unramified σ-invariant character `ψ` such that
`I = Ind_{C,D}(Ξ ⊗ ψ)` is admissible, with twisting map
`relInducedSigmaIntertwiner σ C D (Ξ ⊗ ψ) A_ψ`, where
`A_ψ = twistTwistedIntertwiner (leviAut σ D) ψ _ A`. The value of
`Φ ∘ CTᵀ` on its twisted character is `Φ(Θ_I ∘ CT)`.

1. The kernel of `ψ` is open (`IsUnramifiedCharacter.isOpen_ker`),
   so `Ξ ⊗ ψ` is admissible (`isAdmissible_twist_iff`). It has finite
   length (`finiteLength_twist_iff`). So `I` has finite length
   (`relInduced_finiteLength`). Its induction to `M_B` and the
   direct induction `Ind_{B,D}(Ξ ⊗ ψ)` are admissible
   (`relInduced_isAdmissible`).
2. The carrier of `I` lies in `Type (max v z)`, while
   `IsLeviInductionTransfer` speaks of carriers in `Type z`. The
   private lemma `inductionTransfer_of_finiteLength` extends the
   transfer identity to admissible finite-length representations of
   `M_C` in any universe.
   - Finitely many orbits span a finite-length smooth representation
     (`Plancherel.exists_orbit_generators`).
   - Each orbit is countable, since `M_C` is separable and vectors
     have open stabilizers (`countable_range_orbit`).
   - So the carrier has a countable basis. Reindexing it through
     `Shrink` gives an equivalent smooth representation in `Type z`.
   - Smooth induction of the equivalence (`smoothInducedEquiv`)
     commutes with `relInducedSigmaIntertwiner`. Transport therefore
     preserves the twisted distributions on `M_C` and `M_B` by
     `twistedDistribution_eq_of_equivariant`.

   Hence `Θ_I ∘ CT` is the twisted character of `Ind_{B,C} I` with
   twisting map
   `relInducedSigmaIntertwiner σ B C I (relInducedSigmaIntertwiner σ C D (Ξ ⊗ ψ) A_ψ)`.
3. Induction in stages, `relInductionStagesEquiv` from
   `Langlands.BaseChange.TwistedLeviInductionStages`, is an
   equivalence of `Ind_{B,C} I` with `Ind_{B,D}(Ξ ⊗ ψ)`. It
   intertwines the twisting map of step 2 with
   `relInducedSigmaIntertwiner σ B D (Ξ ⊗ ψ) A_ψ`
   (`relInductionStagesEquiv_twist`). So the two twisted characters
   agree (`twistedDistribution_eq_of_equivariant`).
4. The regularity identity of `Φ` for `ψ` and `Ind_{B,D}(Ξ ⊗ ψ)`
   now gives `Φ(Θ_I ∘ CT) = ∑_{m ∈ s} c(m) ψ(m)`, with the character
   values viewed as complex numbers.

## Dependencies

The module imports `Langlands.BaseChange.TwistedLeviInductionFiniteLength`,
which provides `relInduced_isAdmissible` and `relInduced_finiteLength`.
Through it, the module imports `Langlands.BaseChange.TwistedLeviInductionStages`
and `Langlands.BaseChange.TwistedLeviInductionTransferProof`, which provides
`compactSpace_relParabolic_quotient` and `isOpenMap_relProjection`.
It also imports `Langlands.BaseChange.TwistedCharacter.CompactDomination`,
`Langlands.BaseChange.TwistedCharacter.TwistRegularity`,
`Langlands.Representation.Plancherel.CompactInductionGeneration` and
`Langlands.Representation.Smooth.SmallRealizationProof`.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*
  (1988), Lemma 11.1(b), printed p. 228 (PDF p. 14). Literature ID
  `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
- G. Henniart and B. Lemaire, *Changement de base et induction
  automorphe pour GL_n en caractéristique non nulle* (2011), II.5.7,
  Remarque (1), printed p. 105 (PDF p. 113). Literature ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
