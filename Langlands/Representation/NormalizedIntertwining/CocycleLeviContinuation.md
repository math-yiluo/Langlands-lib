# Whittaker functionals of the two-block inductions at all parameters

Let `π = twoBlockFactors π₀ π₁` be two blocks of ranks `m + 1` and `n + 1`, `τ` the
transposition of the two blocks, and `t : Fin 2 → ℂ` a parameter of the two-block
induction `induced T₀ B₀ π t`. The module `CocycleLeviCoefficient` relates Whittaker
functionals on the balanced line `balancedTwoBlockParameter z = (z/2, -z/2)`. This module
moves these functionals to every parameter and continues the local-coefficient relation
from a half-plane to all regular parameters.

## Functionals at every parameter

- `leviSourceFunctional ψ J t`: flat transport (`extendParameterEquiv`) of a vector of
  `induced T₀ B₀ π t` to the balanced parameter of `t 0 - t 1`, read in Shahidi's source
  induction (`balancedShahidiSourceEquiv`), followed by `J (t 0 - t 1)`.
- `leviTargetFunctional ψ J' t`: flat transport of a vector of the swapped induction at
  `τ t` to the permuted balanced parameter, read in Shahidi's target induction and moved to
  the source induction of the exchanged pair at `-(t 0 - t 1)` (`shahidiTargetSwap`),
  followed by `J' (-(t 0 - t 1))`.
- `leviSourceFunctional_isEntire` and `leviTargetFunctional_isEntire`: if the functionals
  `J z` and `J' z` are analytic on flat families of Shahidi's source inductions, then both
  functionals are entire on the flat transports of a fixed vector. The proof shows that
  these transports form flat families (`balancedShahidiSection_isFlat`,
  `exchangedFlatFamily_isFlat`).

## Commutation with the intertwining integral

- `extendParameterEquiv_comp_apply` and `extendParameterEquiv_refl_apply`: flat transport
  composes, and is the identity from a parameter to itself.
- `extendParameterEquiv_intertwiningIntegral`: flat transport between two parameters that
  differ by a common shift of both exponents commutes with the intertwining integrals at
  the two parameters. The shift multiplies by a power of `|det|` on the whole group, as in
  the module `SegmentCenterShift`.
- `balancedTwoBlockParameter_shift` and `balancedTwoBlockParameter_sub`: `t` is the
  balanced parameter of `t 0 - t 1` shifted by `(t 0 + t 1)/2`.

## Coefficient equations

- `leviCoefficientEquation_halfPlane`: let `ν` be a σ-finite Haar measure, `M` an
  unnormalized presentation of the intertwining integral of `τ` for `ν`
  (`IsUnnormalizedPresentation`), and `C` the Levi-stabilized local coefficient of
  `(π₀, π₁)` for the measures `rectangularMeasure ν (n + 1) (m + 1)`, `μJ`, `μJ'` and the
  Whittaker functionals `ℓ₀`, `ℓ₁` (`IsLeviShahidiLocalCoefficientFor`). Suppose `J` and
  `J'` agree with the Jacquet integrals on cell vectors. Then for some `R`, at every `t`
  with `R < Re(t 0 - t 1)`, `M` is regular and
  `ω₀(-1)^(-(n+1)) C_num(q^{-(t₀-t₁)}) L'_t(M(t) f) = C_den(q^{-(t₀-t₁)}) Λ_t(f)`,
  where `Λ_t` and `L'_t` are the source and target functionals.
- `leviCoefficientEquation_of_halfPlane`: if `J` and `J'` are analytic on flat families
  and a relation `k Pa(q^{-(t₀-t₁)}) L'_t(M(t) f) = Pb(q^{-(t₀-t₁)}) Λ_t(f)` with
  polynomials `Pa`, `Pb` holds on a right half-plane of regular points, then it holds at
  every regular point of `M`. This is `continuedCoefficientEquation` (module
  `CocycleWhittakerContinuation`).
- Auxiliary lemmas: `coefficient_clear` clears the denominator of `k L = c⁻¹ Λ` with
  `c = N / D`, `isEntire_eval_spectralPoint_sub` gives entire functions of the parameter, and
  `isOpen_halfPlane_sub`, `halfPlane_sub_nonempty` describe the half-plane.

## Proof of the half-plane equation

On the half-plane, the presentation `M` is the convergent signed intertwiner, the
denominator of `C` does not vanish, and `C(q^{-z})` is the local coefficient in the sense of
`SatisfiesLeviLocalCoefficientEquation` for every Shahidi section. Moving the parameter
to the balanced line by flat transport and applying `balancedLeviCoefficient_relation`
(module `CocycleLeviCoefficient`) gives the relation with `c = C(q^{-z})`. Clearing the
denominator gives the stated form.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
GL(n)* (1984), printed page 72: the intertwining operator (0.1) converges for `Re(s) ≫ 0`
and continues to a rational function of `q^{-s}`, and the local coefficient `C_χ(s, π)` is
defined by the equation (0.3) between the Whittaker functionals of the two inductions. For
the measure normalization of Theorem 5.1, display (5.2) on printed page 103 identifies the
local coefficient with `ω₂^m(-1) ε'(s, π₁ × π̃₂, ψ)`, and its expansion on printed page 107,
`C_χ(s, π₁ ⊗ π₂) = c(π₁ ⊗ π₂) q^{-n(π₁ ⊗ π₂) s} L(1 - s, π̃₁ × π₂) / L(s, π₁ × π̃₂)`, is a
rational function of `q^{-s}`. The half-plane lemma here does not derive this rationality:
it takes a rational function `C` as input. The continuation lemma then extends the relation,
written with the numerator and denominator polynomials of `C`, from the half-plane to every
regular point of `M`.
