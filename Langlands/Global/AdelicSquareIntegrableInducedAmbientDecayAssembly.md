# Ambient chamber decay from weak-term vanishing, growth and remainders

Module `Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayAssembly`.

| Declaration | Kind |
| --- | --- |
| `StandardParabolicFamily.hasSiegelChamberGrowth_constantTerm_of_radicalInvariant` | theorem |
| `StandardParabolicFamily.exists_siegelRootDecay_of_weakTermVanishing` | theorem |
| `StandardParabolicFamily.hasSiegelLogDecayAlongLevi_of_weakTermVanishing` | theorem |
| `AmbientDecayOfWeakTermVanishingStatement` | definition (`Prop`) |
| `ambientDecayOfWeakTermVanishing` | theorem, proves `AmbientDecayOfWeakTermVanishingStatement` |

All declarations are proved, using only the axioms `propext`, `Classical.choice` and
`Quot.sound`. The module also has two private helper lemmas, an exponential form of
`relativeCharacterDecay` and an elementary polynomial-times-exponential bound.

## Notation

`fam` is a compatible standard parabolic family of `G` over a number field `F`, and
`(fam.T, fam.i, fam.ν, T₀, j)` is an algebraic Siegel setup of `G`. The other notation is:

- `a_G` is the positive map, `δ` the Siegel modulus, and `σ(a) = 1 + log H(a_G(a))` the
  logarithmic height for the matrix embedding `rho`.
- `log|β(a)|` are the simple-root logarithms.
- For a standard index `J` and a simple root `α ∈ J`, `Q = J ∖ α` is `fam.removeSimpleRoot J α`,
  and `C_Q` is the constant term along `P_Q` (`fam.constantTerm`).

`HasSiegelChamberGrowth`, `HasWeightedSiegelChamberGrowth`, `IsWeakConstantTerm` and
`HasSiegelLogDecayAlongLevi` are the Library's notions (modules `AdelicSiegelConstantTermGrowth`,
`AdelicSiegelOrbitGrowth`, `AdelicTemperedVanishingReduction`, `AdelicLeviSiegelDecay`).

## Constant terms of radical-invariant functions

`hasSiegelChamberGrowth_constantTerm_of_radicalInvariant`: if `f` has Siegel chamber growth and
is left invariant under the rational points of the unipotent radical `U_J(F)`, then so does
`C_J f`. The proof is that of the Library's `hasSiegelChamberGrowth_constantTerm`, which assumes
invariance under all of `G(F)`. That proof uses the invariance only to descend the integrand to
`U_J(F) \ U_J(𝔸)`. The average over the compact quotient `U_J(F) \ U_J(𝔸)` is taken on
representatives in one compact set. Conjugating these by the torus point lands in one compact set
(`exists_isCompact_conj_unipotent`), so the growth bound of `f` for the enlarged compact set of
right factors bounds the average.

## Decay along one root

`exists_siegelRootDecay_of_weakTermVanishing`: assume `0 < N`, `rho` closed, and let `φ` satisfy

1. `fam.IsAutomorphicOn hsmooth Kinf rho J φ`;
2. `IsSplitComponentEquivariant (fam.p J) (fam.l J) φ`;
3. `fam.IsWeakConstantTerm hsmooth Kinf rho Q φ 0`;
4. `fam.HasSiegelChamberGrowth j rho φ`;
5. `φ - C_Q φ` has weighted Siegel chamber growth for the weight
   `δ(a)^{1/2} · relativeCharacterDecay j α a`.

Then for every threshold `t` and compact `Ω` there are `ε > 0`, `m` and `C ≥ 0` with

`‖φ(a_G(a) x)‖ ≤ C δ(a)^{1/2} (1 + L)^m e^{-ε log|α(a)|}`

for every `a` in the weak chamber of threshold `t` with `log|α(a)| ≥ 0`, every `x ∈ Ω`, and every
`L ≥ 0` bounding all simple-root logarithms of `a`.

*Proof.* The argument is the one-root step of the Library's ray-decay method, applied to `φ`
with the normalized exponent `λ = 0`.

- `φ` is invariant under `U_J(𝔸)` (`mem_radicalIntegrableSubmodule_of_automorphicOn`).
- `φ` is an eigenvector of the positive split component with parameter `0 + ρ_P`. A point of the
  positive split component is the image of a positive point of `A_J`. That point lies in the
  canonical split-centre subgroup (`imageSubgroup_eq_canonicalSubgroup`), where equivariance
  applies.
- Hypothesis 3 gives a decomposition `C_Q φ = ∑ c_μ` (`IsAutomorphicExponentDecomposition`) with
  no unitary exponents.
- `C_Q φ` has Siegel chamber growth by the first theorem. Here `φ` is invariant under
  `U_Q(F) ⊆ P_∅(F)` (`radical_rationalImage_le_minimalParabolic`,
  `isLeftInvariantUnder_rationalImage_of_le`).
- Choose the fundamental ray `r` of `α` (`exists_siegelFundamentalRays`) and its point `b` of the
  positive split component of `P_Q`. `norm_parameterPower_lt_one_on_relativeSiegelRay` shows
  `|b^μ| < 1` for every exponent with `c_μ ≠ 0`.
- `exists_siegelChamberRayDecay_of_exponentDecomposition` then bounds `C_Q φ` by
  `C₁ δ^{1/2} (1 + L)^{m₁} e^{-ε₁ log|α|}`.
- Hypothesis 5, with `relativeCharacterDecay j α a = e^{-log|α(a)|/[F:ℚ]}` and
  `σ(a) ≤ V(1 + L)` (`exists_logHeight_le_of_simpleRoot_bounds`), bounds `φ - C_Q φ` by
  `C₂ V^{m₂} δ^{1/2} (1 + L)^{m₂} e^{-log|α|/[F:ℚ]}`.
- Add the two bounds with `ε = min(ε₁, 1/[F:ℚ])` and `m = max(m₁, m₂)`.

## Ambient chamber decay

`hasSiegelLogDecayAlongLevi_of_weakTermVanishing`: under hypotheses 1, 2 and 4, together with
hypothesis 3 for every `α ∈ J` and hypothesis 5 for every `α ∈ J`,
`fam.HasSiegelLogDecayAlongLevi j rho J φ` holds. That is, for every threshold `t`, compact
`Ω`, `B ≥ 0` and `p`, there is `C ≥ 0` with `‖φ(a_G(a) x)‖ σ(a)^p ≤ C δ(a)^{1/2}` for `a` in the
weak chamber of threshold `t` whose simple-root logarithms outside `J` are at most `B`, and
`x ∈ Ω`.

*Proof.* As in the Levi assembly of the ray-decay method, let `s` be the largest of `0` and the
logarithms `log|α(a)|` for `α ∈ J`. All simple-root logarithms of `a` are at most `B + s`, so
`σ(a) ≤ V(1 + B + s)`.

- If `s = 0`, the growth bound of hypothesis 4 gives the claim with constant
  `C₀ (V(1 + B))^{m₀ + p}`.
- If `s = log|α(a)|` for some `α ∈ J`, the one-root theorem with `L = B + s` gives
  `C_α V^p δ^{1/2} (1 + B + s)^{m_α + p} e^{-ε_α s}`. The elementary bound
  `(1 + B + s)^n e^{-ε s} ≤ (n!/ε^n) e^{ε(1 + B)}` makes this at most a constant times
  `δ^{1/2}`.

The constant is the sum of these finitely many constants.

`AmbientDecayOfWeakTermVanishingStatement` states the theorem for all data, and
`ambientDecayOfWeakTermVanishing` proves it.

## Relation to the sources

The theorem is a derived relative estimate. It is motivated by the strict exponent bounds in
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995), I.4.1 (p. 49) and
I.4.11 (pp. 74–77), but its hypotheses and conclusion are different.

- *The source.* In I.4.11, an automorphic form with unitary central character is square
  integrable if and only if the real part of each of its cuspidal exponents along every standard
  parabolic `P = MU` is a combination of the roots in `Δ_M` with strictly negative
  coefficients. The sufficiency part of the proof applies the bound of I.4.1,
  with an auxiliary parameter, to show square integrability.
- *This theorem.* It concerns a split-component equivariant function on the parabolic quotient of
  `P_J`, and assumes three things:
  - the vanishing of the weak constant terms along the parabolics `P_{J ∖ α}` of `P_J`;
  - Siegel chamber growth;
  - for each remainder `φ - C_{J ∖ α} φ`, a weighted one-root bound, assumed independently.

  Its conclusion is pointwise logarithmic decay, relative to `δ^{1/2}`, on the part of the
  ambient chamber where the simple-root logarithms outside `J` are bounded.

The proof uses the same exponential damping as the source. It has three steps:

1. Along the fundamental ray of `α`, the exponents of `C_{J ∖ α} φ` are strictly subunitary
   (`norm_parameterPower_lt_one_on_relativeSiegelRay`). This gives one-root exponential decay of
   the constant term relative to `δ^{1/2}`
   (`exists_siegelChamberRayDecay_of_exponentDecomposition`).
2. The assumed weighted bound is applied to the remainder, and the two estimates are added. The
   remainder bound is a hypothesis of the theorem. It is not obtained from the constant term.
3. The decay in the largest of the logarithms `log|α|`, `α ∈ J`, absorbs every power of the
   logarithmic height.

Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107, §3.4, p. 15,
states `𝒜^2(G) ⊂ 𝒞(G)` for square-integrable automorphic forms on `G`, from Mœglin–Waldspurger
I.4.1 and I.4.11. The estimate is used for the pairing (3.7). For induced forms the
corresponding pairing is over `M(𝔸)¹ × K`, and the estimate is applied to the normalized Levi
slices of the inducing form. The conclusion of this module is the ambient estimate, the input
`hDecay` of `StandardParabolicFamily.exists_leviChamberLogDecay` (module
`Langlands.Global.AdelicLeviSiegelDecay`). That theorem restricts it to the positive chambers of
the Levi. So this module supplies an intermediate step towards the Levi estimate. It does not
prove the inclusion of §3.4 itself.
