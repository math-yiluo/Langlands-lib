# The dual identity of the auxiliary test vectors for the continued factors

The module `RationalWeakExpansionAuxiliaryDualFamily` proves a scalar identity between the
positive factor `F₊(z)` and the negative factor `F₋(z⁻¹)` of the c-family on fixed compact
pictures. It holds at every parameter `z` where the intertwining integrals converge and the
other hypotheses hold. This module moves the identity to the *continued* compact factors
(`cFactorContinuedOnCompact`, module `RationalWeakContinuedFactorCompact`) at any parameter
`x₀` where the continued pairs are regular. The identity is assumed on a nonempty open set of
parameters, and nothing is assumed at `x₀` beyond regularity.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- V.1.1 (4), printed pp. 291–292 (one-based PDF pp. 57–58): the constants of the weak
  expansion at regular points.
- Théorème IV.1.1, printed p. 278 (one-based PDF p. 44): the intertwining operators are
  rational in the unramified parameter.

The source does not state the results of this module; they are derived lemmas for the proof of
V.1.1 (4). The source proves (4) through asymptotics in `a ∈ A_{M'}`. Here the comparison is
made at parameters where the integrals converge and is continued in the parameter, which uses
the rationality of Théorème IV.1.1 in the form of clearing pairs
(`exists_continuedPair_clearing`, module `RationalWeakExpansionCValueContinuedPairs`).

## Statements

### Linear algebra

- `comp_eq_smul_comp_of_eq`: if `N = d • A` for linear maps `N, A : S → T` and a scalar `d`,
  then `e ∘ N = d • (e ∘ A)` for every linear map `e : T → U`.
- `continuedDualIdentity_of_clearing`: let `M` be a connected reductive group whose
  valuation-image projection is continuous, and let `X` be its unramified characters. Let `β`
  be a bilinear form, `τ` a vector, `a` a scalar, `u₁, …, u_r` and `b₁, …, b_r` finite
  families, `e` a linear map, `Np` and `Nm` polynomial operator families on `X`, and `dp`,
  `dm` regular functions on `X`. Let `D ⊆ X` be nonempty and open. For `y ∈ D` let `Ap(y)`,
  `Am(y)` be linear operators with `Np(y) = dp(y) Ap(y)` and `Nm(y⁻¹) = dm(y⁻¹) Am(y)`, such
  that for every `v`

  `a ∑ⱼ β(Ap(y) uⱼ, τ) β(Ap(y) v, e(Am(y) bⱼ)) = β(Ap(y) v, τ)`.

  Let `x₀ ∈ X` with `dp(x₀) ≠ 0` and `dm(x₀⁻¹) ≠ 0`, and put `P = dp(x₀)⁻¹ Np(x₀)` and
  `Qm = dm(x₀⁻¹)⁻¹ Nm(x₀⁻¹)`. Then for every `v`

  `a ∑ⱼ β(P uⱼ, τ) β(P v, e(Qm bⱼ)) = β(P v, τ)`.

### The continued factors

The setting is that of `sum_negativeFactor_dualFamily` (module
`RationalWeakExpansionAuxiliaryDualFamily`): `G`, `i`, `ν`, `I`, `I'`, `ζ`, `ζ'`, `n`, the
representation `B` of the Levi subgroup `M = M_I`, the compact open subgroups `K` and `Q`, the
functional `x̌`, the lower ambient group `L` with its compact open subgroup `K'`, the lower test
subgroup `Q'`, a lower test section `t`, a dual family `(u, c, b)` for the average over
`Q ∩ K`, the identification `δ` of lower sections, the constant
`γ = RationalDynamicSource.gammaReal (ζ') K hK` and the pairing `⟨·,·⟩_{K'}`
(`compactPictureDualPairing`). The parameters `y` are unramified characters of `M`.

`sum_continuedFactor_dualFamily`: let `D` be a nonempty open set of parameters such that

- `D` lies in the convergence region of the positive factor (`hDp`), and `y⁻¹` lies in the
  convergence region of the negative factor for every `y ∈ D` (`hDm`);
- every hypothesis of `sum_negativeFactor_dualFamily` that depends on the parameter holds at
  every `y ∈ D` (`hz`, `h₀`, `hA`, `hi₀`, `hi₁`, `h₁`, `h₂₀`, `hx`);
- the hypotheses of `sum_negativeFactor_dualFamily` that do not depend on the parameter hold.

Let `B` be irreducible and admissible, let `sc` be a split component of `M` (`hsc`), let `pp`
be a continued pair of the positive factor regular at the auxiliary parameter of `x₀` (`hpp`)
and `pm` a continued pair of the negative factor regular at the auxiliary parameter of `x₀⁻¹`
(`hpm`). Let `C₊` be the continued compact factor of `pp` at `x₀` and `C₋` that of `pm` at
`x₀⁻¹`. Then for every compact-picture section `v` of `Ind_P^G(B)`

`γ⁻¹ ∑ⱼ ⟨C₊ uⱼ, δ t⟩_{K'} · ⟨C₊ v, δ (C₋ bⱼ)⟩_{K'} = ⟨C₊ v, δ t⟩_{K'}`.

## Proof

`continuedDualIdentity_of_clearing` combines three lemmas of the module
`RationalWeakExpansionAuxiliaryContinuation`. For `y ∈ D`, `clearedDualIdentity_of_eq`
multiplies the original identity by `dp(y)² dm(y⁻¹)` because each left summand contains
two applications of `Ap(y)` and one of `Am(y)`. After replacing `Ap(y)` by `Np(y)` and
`e ∘ Am(y)` by `e ∘ Nm(y⁻¹)` on the left, the right side is
`dp(y) dm(y⁻¹) β(Np(y) v, τ)`. The replacement for the composite uses
`comp_eq_smul_comp_of_eq`. The family `e ∘ Nm` is polynomial by
`IsPolynomialOperatorOn.postcomp`, and `clearedDualIdentity_continuation` extends the
cleared polynomial identity to every parameter.

At `x₀` the regularity hypotheses give `dp(x₀) ≠ 0` and `dm(x₀⁻¹) ≠ 0`.
`dualIdentity_of_cleared` rescales the two polynomial operators by `dp(x₀)⁻¹` and
`dm(x₀⁻¹)⁻¹`, respectively, and uses the two nonzero denominators to cancel the scalar
factors. `LinearMap.comp_smul` moves the inverse negative denominator through `e`,
giving the identity for `P` and `e ∘ Qm`.

For `sum_continuedFactor_dualFamily`, `B^∨` is irreducible and admissible
(`SmoothRep.isIrreducible_contragredient_iff`, `SmoothRep.isAdmissible_contragredient_iff`).
The lower point map of `-ζ'` agrees with that of `ζ'` (`lowerPointHom_eq_of_centralizer`), so
it also maps `K'` into `K`. `exists_continuedPair_clearing` gives two clearing pairs:

- `(dp, Np)` for `pp` on the open set `D`: `Np(y) = dp(y) F₊(y)` for `y ∈ D`, `dp(x₀) ≠ 0`
  and `dp(x₀)⁻¹ Np(x₀) = C₊`;
- `(dm, Nm)` for `pm` on the open set `{y : y⁻¹ ∈ D}`: `Nm(y⁻¹) = dm(y⁻¹) F₋(y⁻¹)` for
  `y ∈ D`, `dm(x₀⁻¹) ≠ 0` and `dm(x₀⁻¹)⁻¹ Nm(x₀⁻¹) = C₋`.

`continuedDualIdentity_of_clearing` then applies to `M`, which is connected reductive
(`lowerAmbient_isConnectedReductive`) and whose valuation-image projection is continuous
(`continuous_rationalValuationImageProjection`). It is applied with `β = compactPictureDualBilin`
on the lower pictures, `τ = δ t`, `a = γ⁻¹`, `e = δ`, `Ap(y) = F₊(y)` and `Am(y) = F₋(y⁻¹)`.
The identity on `D` is `sum_negativeFactor_dualFamily` at each `y ∈ D`.
