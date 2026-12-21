# Shahidi's local-coefficient relation for a given intertwining integral

Notation: `π₀`, `π₁` are smooth representations of `GL_(m+1)(F)` and `GL_(n+1)(F)`,
`B₀ = Shahidi.twoBlocks (m+1) (n+1)`, `π = twoBlockFactors π₀ π₁`, and `τ` is the transposition
of the two blocks. For families `J`, `J'` of Whittaker functionals on Shahidi's source
inductions of `(π₀, π₁)` and `(π₁, π₀)`, the Library's `leviSourceFunctional π₀ π₁ ψ J t` and
`leviTargetFunctional π₀ π₁ ψ J' t` (module `CocycleLeviContinuation`) read them on the induced
models at the parameter `t` and at its exchange `τ t`.

## Results

- `exists_isIntertwiningIntegral_shift`: if `A` is an intertwining integral at `t`
  (`IsIntertwiningIntegral`), there is one at every common shift `t' = t + c`
  (`IsIntertwiningIntegral.centerShift`).
- `leviCoefficientEquation_of_isIntertwiningIntegral`: assume
  - `ω₀`, `ω₁` are central characters of `π₀`, `π₁`;
  - Shahidi's source inductions of both orderings are of Whittaker type at every parameter;
  - `ℓ₀`, `ℓ₁` are nonzero Whittaker functionals of `π₀`, `π₁`;
  - `J z` and `J' z` are given on cell sections by the Shahidi Jacquet integrals of `ℓ₀ ⊗ ℓ₁`
    and `ℓ₁ ⊗ ℓ₀`, for Haar measures `μJ`, `μJ'` on the rectangular matrices;
  - `C` is the Levi-stabilized local coefficient
    (`IsLeviShahidiLocalCoefficientFor`) of `π₀ ⊗ π₁` for `ℓ₀`, `ℓ₁`, these Jacquet measures
    and the intertwining measure `rectangularMeasure ν (n+1) (m+1)`, where `ν` is a Haar
    measure on `F`.

  Then there is a real `R` such that for every `t` with `Re(t₀ - t₁) > R`, writing
  `x = q^{-(t₀ - t₁)}`, the denominator `C_den(x)` is nonzero. Moreover, for every
  intertwining integral `A` of `τ` at `t` with measure `ν` and every induced vector `f`,

  `ω₀(-1)^{-(n+1)} · C_num(x) · leviTargetFunctional J' t (A f) = C_den(x) · leviSourceFunctional J t f`.

## Proof

The half-plane and the nonvanishing of the denominator come from the definition of the local
coefficient. Given `t`, let `z = t₀ - t₁` and let `s'` be the balanced parameter of `z`
(`balancedTwoBlockParameter`), a common shift of `t`. The intertwining integral `A` gives one,
`A'`, at `s'`, and the flat transport `extendParameterEquiv` intertwines `A` with `A'`
(`extendParameterEquiv_intertwiningIntegral`). The local-coefficient identity at `z`, applied to
the transported vector, together with the Library's `balancedLeviCoefficient_relation`, gives
the relation at `s'`. Clearing the coefficient (`coefficient_clear`) and reading both
functionals back at `t` gives the stated equation.
