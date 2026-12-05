# Reduction: `κ`-lifts and normalized parabolic induction

Module `Langlands.BaseChange.CyclicInductionInducedLiftReduction`.

## Statement

`CyclicInductionInducedLiftReductionStatement.{u, v, uV, uW}` is the implication

`KappaVanDijkStatement.{u, uV} → RadicalConjugationPushforwardStatement.{u} →
RadicalConjugationPushforwardStatement.{v} → CyclicInductionLeviTransferFactorStatement.{u, v} →
CyclicInductionLeviLiftStatement.{u, v, uV, uW} → CyclicInductionInducedLiftStatement.{u, v, uV, uW}`,

and `cyclicInductionInducedLiftReduction` proves it. The conclusion is Henniart–Herb (1995), §4.6,
Proposition, with the operator and constant of Henniart–Lemaire (2010), 3.7, Proposition. It is
in the form without irreducibility of the induced representations, and the proof never uses
irreducibility.

## Relation to the sources

Henniart–Herb (1995), §4.6 (printed pp. 149–150), prove the Proposition from Proposition 3.11,
the comparison of transfer factors on the Levi subgroup (§4.6, Lemma 1), the formula for the
twisted character of an induced representation (§4.6, Lemma 2) and the usual formula for the
character of an induced representation (Clozel 1984, Theorem 2). Henniart–Lemaire
(2010), 3.7 (printed pp. 58–59), expand both induced characters by formulas (*) and (**), regroup
the sums over conjugacy classes of the Levi subgroup and use the comparison 3.6. The proof here
follows the same plan with distributions in place of characters: the `κ`-twisted van Dijk formula
(`KappaVanDijkStatement`) and the ordinary one replace (*) and (**), and the comparison on the
Levi subgroup is a comparison of orbital integrals of constant terms
(`leviKappaMatchAt_constantTerm`), obtained from a `κ`-weighted descent of orbital integrals (as
in Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
nulle* (2011), II.4.5 (1), printed p. 86) and the transfer-factor comparison 3.6
(`CyclicInductionLeviTransferFactorStatement`). The descent and the matching of constant terms
are the argument of this module and its helpers, not steps of the 1995 and 2010 proofs.

## Proof

Let `Π = i(π₁, …, π_r)` on `G = GL_{md}(F)` and `T = i(τ₁, …, τ_r)` on `H = GL_m(E)`. Let
`A = inducedKappaIntertwiner` and `c = κ(h ε)⁻¹ c₁ ⋯ c_r`.

- *The constant.* `c ≠ 0`, because each `c_a ≠ 0` and `κ(h ε)` lies on the unit circle.
- *The operator.* `A` is nonzero (`inducedKappaIntertwiner_ne_zero`) and satisfies
  `Π(g) A = κ(det g) A Π(g)` (`inducedKappaIntertwiner_comp`).
- *The trace identity.* Let `μG`, `μH` be Haar measures and let `φ`, `f` be matching functions
  with the required supports. Write `μG = s · μG₀` and `μH = t · μH₀`, where `μG₀`, `μH₀` give the
  maximal compact subgroups volume one (`exists_eq_smul_normalized`). Then:
  - `KappaVanDijkStatement` at `μG₀` gives `tr(Π(φ) A) = s · tr(ρ(ψ) A_M)` for the Levi tensor
    product `ρ = π₁ ⊗ ⋯ ⊗ π_r`, `A_M = A₁ ⊗ ⋯ ⊗ A_r` and the `κ`-weighted constant term
    `ψ = kappaParabolicConstantTerm F (scaledBlockShape B d) κ φ`. Its hypothesis on `ψ` is
    `kappaParabolicConstantTerm_apply_unipotentSubgroup`. The measure scaling is
    `twistedDistribution_smul_measure`.
  - The Library's `TwistedVanDijk.twistedVanDijk`, at `E = F`, `σ = 1` and with the identity
    intertwiners `oneSigmaIntertwiner`, gives `tr T(f) = t · tr (τ₁ ⊗ ⋯ ⊗ τ_r)(f_P)` for the
    constant term `f_P = kappaParabolicConstantTerm E B 1 f` (`distribution_smul_measure`,
    `inducedSigmaIntertwiner_one_toLinearMap`, `leviTensorIntertwiner_one_toLinearMap`,
    `twistedDistribution_one`).
  - `CyclicInductionLeviLiftStatement` is applied to `s κ(h ε) · ψ` and `t · f_P` with the Levi
    Haar measures `orbitalDescentLeviHaar`. Its support hypotheses come from
    `isRegularSemisimple_of_kappaParabolicConstantTerm_ne_zero`,
    `isRegularSemisimple_restriction_of_kappaParabolicConstantTerm_ne_zero`,
    `restrictionEmbedding_leviEmbedding_scaled` and `isRegularSemisimple_block`. Its matching
    hypothesis is `leviKappaMatchAt_constantTerm`. It gives
    `s κ(h ε) tr(ρ(ψ) A_M) = c₁ ⋯ c_r · t · tr (τ₁ ⊗ ⋯ ⊗ τ_r)(f_P)`.
  - Combining the three identities gives `tr(Π(φ) A) = c · tr T(f)`.
