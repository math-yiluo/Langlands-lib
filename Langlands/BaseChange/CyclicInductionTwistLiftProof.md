# `κ`-lifts and twists by characters: proof

`Langlands.BaseChange.cyclicInductionTwistLift` proves
`CyclicInductionTwistLiftStatement` (Henniart–Herb, Proposition 4.5 (b)) at
its four universe parameters. The module also proves its case for the real
powers of the normalized absolute values, `IsKappaLift.realPowerTwist`.

## Helper results

- `continuous_algebraNorm_of_moduleTopology`: the norm of a finite
  `F`-algebra with its module topology is continuous, being the determinant
  of the left-multiplication matrix in a basis.
- `isLocallyConstant_units_character`: a continuous character
  `Fˣ → ℂˣ` of a nonarchimedean local field is locally constant (the units
  are locally profinite, and `RankinSelberg.isLocallyConstant_of_continuous_complex_character`
  applies).
- `schwartzBruhatWeight χ hχ f` is the Schwartz–Bruhat function `g ↦ f(g) χ(g)`
  for a locally constant `χ`.
- `twistedDistribution_twist_eq_weight` and `distribution_twist_eq_weight`:
  for a locally constant character `χ` of `G` and an admissible `ρ` whose
  twist is admissible, the twisted trace of `twist χ ρ` against `A` at `f`
  is that of `ρ` at `f · χ`, and the same for the ordinary trace. The
  integrands `f(g) • χ(g) • ρ(g) v` and `(f(g) χ(g)) • ρ(g) v` agree.
- `weightedOrbitalIntegral_mul_classFunction` and
  `orbitalIntegral_mul_character`: for a character `χ : G →* ℂˣ`,
  multiplying the test function by `χ` multiplies the weighted orbital
  integral, and the orbital integral, at `δ` by `χ(δ)`, because
  `χ(x⁻¹ δ x) = χ(δ)` on the whole orbit. The proof compares the descended
  integrands on the coset space and uses `integral_const_mul`, which needs
  no integrability.
- `kappaOrbitalIntegral_mul_det`: the `κ`-orbital integral of
  `φ · (χ ∘ det)` at `γ` is `χ(det γ)` times that of `φ`, in both cases of
  its definition.
- `AreKappaMatching.mul_det`: if `φ` and `f` match, so do `φ · (χ ∘ det)`
  and `f · (χ ∘ N_{E/F} ∘ det)`. At `γ ∈ H` regular in `G`, the two weights
  multiply the two sides of the matching identity by `χ(det(ι γ))` and
  `χ(N_{E/F}(det γ))`, which are equal by `determinant_restrictionEmbedding`.

## The proof

From `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` take `c ≠ 0`, the operator
conditions and the trace identity. The operator `A` is still nonzero, and
`χ(det g) π(g) A = κ(det g) A χ(det g) π(g)` follows from
`π(g) A = κ(det g) A π(g)`. For Haar measures `μG`, `μH` and matching
`φ`, `f` with the support conditions, the weighted functions
`φ' = φ · (χ ∘ det)` and `f' = f · (χ ∘ N_{E/F} ∘ det)` satisfy the same
support conditions (their supports are smaller) and match. The twisted
trace of `πχ` at `φ` is that of `π` at `φ'` and the trace of `τχ` at `f` is
that of `τ` at `f'`, so the trace identity for `(φ', f')` is the identity
for the twists at `(φ, f)`.

## The real powers

`realPowerCharacter_fieldNormUnits_norm` writes `|x|_E^s` as
`|N_{E/F}(x)|_F^s` on `Eˣ`, by
`TwistedLocalDescent.residueNormalizedAbsoluteValue_norm`. With
`χ = |·|_F^s`, `realPowerTwist (determinantNorm E m) s τ` is then the twist
of `τ` by `χ ∘ N_{E/F} ∘ det` and `realPowerTwist (determinantNorm F (m * d)) s π`
is the twist of `π` by `χ ∘ det`, and `IsKappaLift.realPowerTwist` follows
from `cyclicInductionTwistLift`. The character `|·|_F^s` is continuous,
being a function of the locally constant `Plancherel.fieldNormUnits F`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Proposition
4.5 (b), printed p. 149. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
