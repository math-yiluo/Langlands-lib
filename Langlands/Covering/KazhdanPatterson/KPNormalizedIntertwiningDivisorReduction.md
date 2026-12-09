# The normalized intertwining operators on root divisors, from the simple roots and the cocycle

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningDivisorReduction` proves

`kpNormalizedIntertwiningDivisorStatement_of_inputs :
  KPNormalizedIntertwiningSimpleDivisorStatement → KPNormalizedIntertwiningCocycleStatement →
    KPNormalizedIntertwiningDivisorStatement`

(namespace `Langlands.KazhdanPatterson`, one universe `u` for the number field). The target
`KPNormalizedIntertwiningDivisorStatement` (module
`Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement`) says that for a
family `N` of normalized intertwining operators of Kazhdan and Patterson
(`IsKPNormalizedIntertwiningFamily`), every positive root `α = (i, j)`, its root character `χ` and
every permutation `w`,

`N (w s_α) (F ν) = N w (F ν)`

at every `ν` of the strip `S(λ)` on the divisor `χ ‖·‖^{n(νᵢ - νⱼ)} = 1`. The two hypotheses are
the simple-root case at `w = 1` and the cocycle relation of `N`
(module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCocycleStatement`, whose page
explains them and their sources). Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS
59 (1984), p. 113) prove the identity for a simple root; this module passes from simple roots to
all positive roots by conjugation with a permutation, and from points near the centre of the
divisor to the whole divisor in the strip by the identity theorem.

Notation is that of the two statement pages: `ω` with real exponent `λ` (written `l`), a section
`f ∈ 𝓕₀(ω)`, a flat family `F` through `f`, and `(bν)_k = ν_{b⁻¹ k}`.

## Results

- `IsKPRootPowerHeckeCharacter.weyl`: if `χ` is the root character of `(i, j)` for `ω`, it is the
  root character of `(u i, u j)` for the conjugate `ᵘω = kpEisensteinWeylCharacter u ω` of `ω` by
  the lift `σ(P_u)` of the permutation matrix of `u`.
- `IsKPRootPowerHeckeCharacter.add_re_eq_of_divisor`: on the divisor of the root character `χ` of
  `(i, j)`, `i ≠ j`, the real parts satisfy `λᵢ + Re νᵢ = λⱼ + Re νⱼ`.
- `KPNormalizedIntertwiningCocycleProperties.swap_eq_of_near_center`: the divisor identity at the
  points `ν` with `n((λ_m + Re ν_m) - (λ_k + Re ν_k)) < 1` for all `k`, `m` (both orders), from the
  two properties.
- `kpNormalizedIntertwiningDivisorProperties_of_inputs`: for a cover on which every admissible
  `ω` has Hecke root characters for all roots (hypothesis `hroot`), the two properties imply
  `KPNormalizedIntertwiningDivisorProperties`.
- `kpNormalizedIntertwiningDivisorStatement_of_inputs`: the reduction for the cover of Kazhdan and
  Patterson, with `hroot` supplied by `kpWeil_exists_isKPRootPowerHeckeCharacter`.

## Proof

**Root characters under conjugation** (`IsKPRootPowerHeckeCharacter.weyl`). The root character
of `(u i, u j)` for `ᵘω` is tested on elements `m`, `m'` of the cover lying over the diagonal
matrices `diag(x at u i, x⁻¹ at u j)` and `diag(-1 at u i)`. Conjugation by `g = σ(P_u)` (whose
image is the permutation matrix `P_u`) maps them to elements over `diag(x at i, x⁻¹ at j)` and
`diag(-1 at i)`; the private lemma `permutation_conj_diagonal` computes
`P_w diag(t) P_w⁻¹ = diag(t ∘ w⁻¹)`. The root character of `(i, j)` for `ω` evaluates `ω` there,
and `IsConjugateCharacter.apply_eq` transports the value back to `ᵘω`
(`isConjugateCharacter_iff_kpEisensteinWeylCharacter`).

**Real parts on the divisor** (`add_re_eq_of_divisor`). Take an idele `x` with `‖x‖ ≠ 1`
(`exists_full_ne_one`). Taking absolute values in `χ(x) ‖x‖^{n(νᵢ - νⱼ)} = 1` and using
`‖χ(x)‖ = ‖x‖^{n(λᵢ - λⱼ)}` (`IsKPRootPowerHeckeCharacter.norm_onIdeles`) gives
`‖x‖^{n((λᵢ + Re νᵢ) - (λⱼ + Re νⱼ))} = 1`, so the exponent vanishes.

**Near the centre** (`swap_eq_of_near_center`). Let `i < j`, `k₁ = i + 1`, `u` the
transposition of `j` and `k₁` and `s₀` that of `i` and `k₁`. Then `u i = i`, `u j = k₁`,
`u⁻¹ = u` and `s₀ = u s_α u⁻¹`, so `w s_α = (w u⁻¹ s₀) u`. Put `ω₁ = ᵘω` (admissible with exponent
`λ ∘ u⁻¹` by `IsKPEisensteinCharacter.weyl` and `IsKPEisensteinExponent.weyl`) and `ν₁ = uν`; by
`IsKPRootPowerHeckeCharacter.weyl`, `χ` is the root character of the simple root `(i, k₁)` for
`ω₁`, and `ν₁` lies on its divisor since `ν₁ i - ν₁ k₁ = νᵢ - νⱼ`. The hypothesis on `ν` puts `ν`
and all its permutations in the strips needed below. The cocycle property for `(w u⁻¹ s₀, u)`
gives `N (w s_α) (F ν) = N (w u⁻¹ s₀) (N u (F ν))` and a section `f₁ ∈ 𝓕₀(ω₁)` with
`N u (F ν) = F₁ ν₁`, `F₁ = flatBorelFamily f₁`. The cocycle property for `(w u⁻¹, s₀)` at
`(ω₁, f₁, ν₁)` gives `N (w u⁻¹ s₀) (F₁ ν₁) = N (w u⁻¹) (N s₀ (F₁ ν₁))`, the simple-root property
gives `N s₀ (F₁ ν₁) = F₁ ν₁`, and the cocycle property for `(w u⁻¹, u)` gives
`N (w u⁻¹) (F₁ ν₁) = N w (F ν)`.

**The whole strip** (`kpNormalizedIntertwiningDivisorProperties_of_inputs`). Choose root
characters `χ k m` of all positive roots (`hroot`) and completed L-functions of them and of their
inverses (`HeckeCharacter.exists_isCompletedLFunction`); then item 1 of
`IsKPNormalizedIntertwiningFamily` makes `ν ↦ N w' (F ν) g` holomorphic on `S(λ)` for every `w'`
and `g`. Put `e_k = λ_k + Re ν_k` and consider the complex line

`L(z)_k = ν_k - e_k + z e_k`,

so `λ_k + Re L(z)_k = Re z · e_k`, `L(1) = ν`, and `L(z)ᵢ - L(z)ⱼ = νᵢ - νⱼ` because `eᵢ = eⱼ` on
the divisor. The set `T = L⁻¹(S(λ))` is open (`NormalizedIntertwiningOperator.isOpen_strip`) and
convex, and contains `0` and `1`. The function
`φ(z) = N (w s_α) (F (L z)) g - N w (F (L z)) g` is holomorphic on `T`, and it vanishes near `0`,
where `|n Re z (e_m - e_k)| < 1` for all `k`, `m`, by the previous step (every `L(z)` lies on the
divisor). By the identity theorem
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`, with `T` preconnected since
convex) `φ(1) = 0`.

**The Kazhdan–Patterson cover** (`kpNormalizedIntertwiningDivisorStatement_of_inputs`). The binders
of the three statements agree; `hroot` is `kpWeil_exists_isKPRootPowerHeckeCharacter` with the
rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33), §II.1, p. 113:
  the identity `I''_{w s} f = I''_w f` on the divisor of a simple root `α`, from the identity
  `α_*(⊗_v I''_{s,v} f_v) = ⊗_v f_v`.
