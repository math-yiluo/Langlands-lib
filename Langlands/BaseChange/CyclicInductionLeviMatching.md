# Matching of constant terms on the block Levi subgroups

Module `Langlands.BaseChange.CyclicInductionLeviMatching`.

## Main result

`leviKappaMatchAt_constantTerm` takes three inputs:
`RadicalConjugationPushforwardStatement` over `F` and over `E`, and
`CyclicInductionLeviTransferFactorStatement`. Let `E/F` be cyclic of degree `d`, and let `κ`,
`b`, `B = (m_a)`, `e_a`, `h` and `e₀ = h ∏ e_a` be as in `CyclicInductionInducedLiftStatement`.
Take Haar measures `μG` on `G = GL_{md}(F)` and `μH` on `H = GL_m(E)`. Let `φ` be supported in
the regular semisimple set and `f` supported in the elements with regular semisimple restriction
of scalars, with `φ` and `f` matching (`AreKappaMatching`) for `e₀`. Write
`ψ = kappaParabolicConstantTerm F (scaledBlockShape B d) κ φ` and
`f_P = kappaParabolicConstantTerm E B 1 f` for the constant terms. Then at every `γ ∈ M_H`

`LeviKappaMatchAt … (μG(K_G) κ(h ε) · ψ) (μH(K_H) · f_P) γ`

holds for the Levi Haar measures `orbitalDescentLeviHaar`. Here `ε = inductionBlockSign F B d`,
and `K_G`, `K_H` are the maximal compact subgroups.

## Relation to the sources

This is a distributional analogue of the Levi comparison in Henniart–Herb, *Automorphic
induction for GL(n)*, Duke Math. J. 78 (1995), §4.6 (printed pp. 149–150), and Henniart–Lemaire,
*Formules de caractères pour l'induction automorphe*, J. reine angew. Math. 645 (2010), 3.6–3.7
(printed pp. 57–59). Those proofs compare characters: they write the twisted character of the
induced representation and the character of the induced representation by the induced-character
formulas and regroup the sums over Levi conjugacy classes, using the comparison of transfer
factors of 3.6. The argument here compares orbital integrals of test functions instead. It
combines the transfer-factor comparison of 3.6 (`CyclicInductionLeviTransferFactorStatement`)
with a `κ`-weighted version of the descent of orbital integrals to the Levi subgroup, as in
Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
nulle*, Mém. SMF 124 (2011), II.4.5 (1), printed p. 86 (module
`Langlands.BaseChange.KappaOrbitalDescent`).

## Proof

Write `x = leviRestriction b B γ`. By `restrictionEmbedding_leviEmbedding_scaled`, the image of
`γ` in `G` is `leviEmbedding x`.

*`x` not regular semisimple in `G`.* Both orbital integrals vanish. The constant terms vanish at
every element that is not regular semisimple in `G`
(`isRegularSemisimple_of_kappaParabolicConstantTerm_ne_zero`,
`isRegularSemisimple_restriction_of_kappaParabolicConstantTerm_ne_zero`). This property is
invariant under conjugation (`charpoly_conj`, `charpoly_restrictionMatrixAlgHom_congr`).

*`x` regular semisimple in `G`.* Then:

- The centralizers lie in the Levi subgroups
  (`glCentralizer_le_leviSubgroup_of_isRegularSemisimple`). The Levi centralizer measures are
  transported to `G` and `H` by `leviCentralizerEquiv`, and compatible quotient measures are
  chosen there (`compatibleMeasureExists`). The transported measures satisfy the measure
  condition of `KappaMatchAt`, by `restrictionEmbedding_leviEmbedding_scaled` and the hypothesis
  of `LeviKappaMatchAt`.
- The matching of `φ` and `f` at `leviEmbedding γ` gives
  `Δ_{e₀}(γ) Λ^G_κ(φ, γ) = Λ^H(f, γ)`. The `κ`-orbital integral is the weighted one because
  `κ ∘ det` is trivial on the centralizer
  (`kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding`).
- `weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward` is applied on `G` with
  `κ` and on `H` with the trivial character (`weightedOrbitalIntegral_eq_orbitalIntegral`). Its
  pushforward hypothesis comes from `RadicalConjugationPushforwardStatement`, with
  `c = |D_{G/M}(x)|^{-1/2}`. The relative discriminant is invariant under conjugation in the Levi
  (`relativeParabolicDiscriminant_conj`) and nonzero (`relativeParabolicDiscriminant_ne_zero`).
  On `H`, the absolute value of `E` is that of `F` composed with the norm
  (`TwistedLocalDescent.residueNormalizedAbsoluteValue_norm`). This gives
  `Λ^G_κ(φ, γ) = μG(K_G) |D_{G/M_G}(x)|^{-1/2} Λ^{M_G}_κ(ψ, x)` and
  `Λ^H(f, γ) = μH(K_H) |N D_{H/M_H}(γ)|^{-1/2} Λ^{M_H}(f_P, γ)`.
- `CyclicInductionLeviTransferFactorStatement` gives
  `Δ_{e₀}(γ) |N D_{H/M_H}(γ)|^{1/2} = κ(h ε) ∏_a Δ_{e_a}(γ_a) |D_{G/M_G}(x)|^{1/2}`. A linear
  combination of the three identities is the statement.

## Auxiliary results

- `weightedOrbitalIntegral_const_smul`: scaling the function scales the weighted orbital
  integral.
- `TraceFormula.weightedOrbitalIntegral_eq_zero_of_forall` and `TraceFormula.orbitalIntegral_eq_zero_of_forall`: an
  orbital integral vanishes when the function vanishes on the conjugacy class.
- `continuous_one_circle`: the trivial character is continuous.
