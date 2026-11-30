# Conjugacy of the discrete inducing data of dynamic normalized inductions

This module puts the uniqueness of the discrete inducing datum of an irreducible
tempered representation into the dynamic setting of
`DynamicOppositeStandardIntertwining`. The input is the Library's
`temperedIrreducibleDiscreteSeriesUniqueness`
(`TemperedIrreducibleDiscreteSeriesUniquenessProof`; Renard, *Représentations des
groupes réductifs p-adiques*, VII.2.6, second assertion). In Waldspurger 2003 the
same fact is used, with Proposition III.4.1, in the proof of Proposition V.1.1
(printed p. 289) to see that the lower induced representations are pairwise
non-isomorphic. All results here are derived inside the Library.

## Main theorem

`exists_conjugation_of_normalizedInduction_embedding`. Let `G` be connected
reductive over a nonarchimedean local field `F`, and let `χ₁`, `χ₂` be cocharacters
of `G`. For `j = 1, 2` let `A_j` be an irreducible smooth representation of
`levi χ_j` (carriers in one universe `uV`, independent of the universe `u` of
`F`), square integrable modulo a central subgroup `C_j` that is an actual split
center (`IsActualSplitCenter χ_j C_j`), for a Haar measure on `levi χ_j ⧸ C_j`.
Write `I_j` for the normalized induction of `A_j` along `decomposition χ_j`.
Assume `I₁` is irreducible and there is an injective intertwining map
`f : I₁ → I₂`. Then there are

* `g ∈ G(F)` with `x ∈ levi χ₁ ↔ g x g⁻¹ ∈ levi χ₂` for all `x ∈ G(F)`, and
* a linear equivalence `E : A₁ ≃ A₂` with
  `E (A₁(m) x) = A₂(g m g⁻¹) (E x)` for all `m ∈ levi χ₁`.

The instance binders are named `hCN₁ mC₁ bC₁ hmu₁` and `hCN₂ mC₂ bC₂ hmu₂`.

## Proof

`parameterPullback_isSquareIntegrableModCenter`. For a presentation
`d : ParabolicData χ ψ T a` and a representation `B` of `levi χ` that is square
integrable modulo the image `C` of the split component `a`, the pullback of `B`
to the intrinsic points of `parameterScheme χ` along `parameterHomeomorph χ` is
square integrable modulo the full center, for every Haar measure on the central
quotient. This is `presentation_isSquareIntegrable`
(`DynamicRegularUnitaryInduction`) followed by the published
`isSquareIntegrableModCenter_pullback_of_modCentralSubgroup`; the two pullbacks
have the same action because the two maps into `G(F)` agree.

`exists_conjugation_of_presentations` is the theorem for two presentations
`d₁ : ParabolicData χ₁ χ₁ T₁ a₁` and `d₂ : ParabolicData χ₂ χ₂ T₂ a₂` given as
variables.

1. *Universes.* The uniqueness statement takes the irreducible representation of
   `G(F)` and the two inducing representations in one universe, while `I₁` lives in
   `max u uV`. The representations `A_j` are therefore replaced by their lifts
   `B_j = SmoothRep.universeLift A_j` to `max uV u`. Irreducibility and square
   integrability pass to `B_j` along `SmoothRep.universeLiftEquiv`, and
   `normalizedInductionEquivOfEquiv` gives equivalences `N_j` between the
   inductions of `A_j` and of `B_j`. Let `π` be the induction of `B₁`; it is
   irreducible because `I₁` is.
2. *Represented inductions.* Let `σ_j` be the pullback of `B_j` to the points of
   `parameterScheme χ_j`. The published `representedDynamicInductionEquiv` and
   `normalizedInductionLeviEquiv` give an equivalence `R_j` from the induction of
   `B_j` to the represented induction `leviInductionFunctor … σ_j` of the
   presentation. Thus `π` embeds in the represented induction of `σ₁` by `R₁` and
   in that of `σ₂` by `R₂ ∘ N₂ ∘ f ∘ N₁⁻¹`.
3. *Uniqueness.* `temperedIrreducibleDiscreteSeriesUniqueness` gives `g ∈ G(F)`, a
   scheme isomorphism `φ` between the two parameter schemes with
   `φ ≫ l₂ ≫ p₂ = l₁ ≫ p₁ ≫ Int(g)`, and a linear equivalence `E'` with
   `E' (σ₁(m) x) = σ₂(φ m)(E' x)`.
4. *Points.* Since `l_j ≫ p_j` is the canonical inclusion of the centralizer, the
   relation on morphisms gives
   `parameterHomeomorph χ₂ (φ m) = g · parameterHomeomorph χ₁ m · g⁻¹` in `G(F)`.
   Applying this to `φ` and to `φ⁻¹` gives the equivalence
   `x ∈ levi χ₁ ↔ g x g⁻¹ ∈ levi χ₂`. Conjugating `E'` by the lifting
   equivalences `ULift.moduleEquiv` gives `E`, and its intertwining property is
   that of `E'` read through the last identity.

`exists_conjugation_of_normalizedInduction_embedding` instantiates the two
presentations at `DynamicCommonLeviPresentations.parabolicData` with the split
components supplied by the two `IsActualSplitCenter` hypotheses.
