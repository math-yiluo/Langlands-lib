# Finite twist-orbit interpolation in a Levi Hecke corner

The theorem `twistedLeviFiniteOrbitCorner` proves
`TwistedLeviFiniteOrbitCornerStatement.{u,v,z}` with all three universes free
and no further hypotheses. It installs the local-field structure on `E` with
`LocalField.FiniteExtension.valuativeRel` and
`LocalField.FiniteExtension.isLocalField_of_isModuleTopology`. The
topological and measurable instances on the Levi products are the ones the
statement itself fixes. The core of the proof is the general corner
interpolation `finiteTwistCornerInterpolation` from
`Langlands.BaseChange.TwistedCharacter.FiniteTwistCornerInterpolation`,
applied with the data below.

## The determinant lattice

The degree map is `leviDeterminantOrder E B`, the block determinant orders
`B.Levi E → (Fin B.length → Multiplicative ℤ)` from
`Langlands.BaseChange.TwistedCharacter.LeviTwistInterpolation`. That module
proves the facts used here: the map is locally constant
(`isLocallyConstant_leviDeterminantOrder`), and it is invariant under
`leviAut σ B` (`leviDeterminantOrder_leviAut`). The second fact needs `σ`
continuous, which follows from `IsModuleTopology.continuous_of_linearMap`.
Every unramified character of the Levi product factors through it
(`exists_character_comp_leviDeterminantOrder`). This file adds four private
facts:

- every compact subgroup, in particular `K`, lies in the kernel
  (`leviDeterminantOrder_eq_one_of_mem_compact`, from
  `determinantOrderHom_eq_one_of_mem_compact`);
- on the block scalar uniformizer powers `leviUniformizerCenter E B x`, the
  coordinate of block `i` is `(B.size i) * x i`. The composite with the
  center is therefore injective
  (`injective_leviDeterminantOrder_on_uniformizerCenter`);
- its image has finite index, with coset representatives `k` satisfying
  `0 ≤ k i < B.size i` (`finite_leviDeterminantOrder_quotient`);
- characters of the lattice separate its points: the character
  `x ↦ 2 ^ (x i)` detects coordinate `i`
  (`determinantLatticeCharacters_separate`).

## Laurent expansions from regularity

The private lemma `exists_laurent_characterTwist` specializes
`IsLeviSigmaInducedRegularFunctional σ B μ Φ` to induction from the whole
Levi, `C = B`. For an irreducible admissible `π` with `A : π ≅ π ∘ θ` it
produces a finitely supported `P` on the lattice. Twisting by `χ ∘ p` then
satisfies `Φ (characterTwistDistribution (χ ∘ p) (d π A)) =
finsuppCharacterSum P χ` for all lattice characters `χ`. Here
`relParabolic E B B` is the whole Levi and `relProjection` is the identity
(`relParabolic_self`, `relProjection_self`), so `smoothInducedTopEquiv`
identifies the induced representation with the twist `twist (χ ∘ p) π`.
Evaluation at the identity intertwines `relInducedSigmaIntertwiner` with
`twistTwistedIntertwiner` (`eval_relInducedSigmaIntertwiner`), and
`twistedDistribution_eq_of_equivariant` equates the two twisted
distributions. Then `twistedDistribution_twist_eq_comp` rewrites the twisted
distribution of the twist as the character twist of the original one. The
finite sum `∑ g ∈ s, c g * χ (p g)` given by regularity becomes a
`finsuppCharacterSum` after pushing the coefficients forward along `p`.

## Assembly

For each `τ ∈ s` the proof fixes an isomorphism `A τ : τ ≅ τ ∘ θ` from the
hypothesis. `admissibleSchur_centralCharacter` gives the central character
`ξ τ`, and `ω τ = ξ τ ∘ leviUniformizerCenter E B`. Through
`Hecke.integratedAction_leftTranslate`, left translation of tests by
`leviUniformizerCenter E B a` multiplies the twisted distribution by
`ω τ a`. Now `finiteTwistCornerInterpolation` applies with `θ = leviAut σ B`,
`p = leviDeterminantOrder E B` and `c = leviUniformizerCenter E B`, using the
lattice facts above and the Laurent expansions. It returns one
`K`-bi-invariant test `f` with `D[χ] (d τ) f = Φ (D[χ] (d τ))` for every
`τ ∈ s` and every lattice character `χ`.

Let `π` be an irreducible admissible representation with an isomorphism
`Aπ : π ≅ π ∘ θ`, equivalent to `twist ψ τ` for some `τ ∈ s` and some
`θ`-invariant unramified character `ψ`. Write `ψ = χ ∘ p`. The twisted pair
`(twist ψ τ, twistTwistedIntertwiner θ ψ _ (A τ))` has twisted distribution
`D[χ] (d τ)` (`twistedDistribution_twist_eq_comp`). By
`exists_twistedDistribution_eq_smul_of_equiv`, the twisted distribution of
`(π, Aπ)` is a scalar multiple of it. Linearity of `Φ` then gives the equality
for `(π, Aπ)`.

## Provenance

The interpolation of a regular functional on finitely many unramified twist
orbits follows Bernstein–Deligne–Kazhdan, *Trace Paley-Wiener theorem for
reductive p-adic groups*, J. Analyse Math. 47 (1986), §4.2, printed
pp. 184–185. Rogawski, *Trace Paley–Wiener theorem in the twisted case*,
Trans. Amer. Math. Soc. 309 (1988), invokes that argument for twisted traces
in the proof of Proposition 11.2, printed p. 229. The determinant-lattice
normalization and the corner projection are steps of the Lean proof described
above.
