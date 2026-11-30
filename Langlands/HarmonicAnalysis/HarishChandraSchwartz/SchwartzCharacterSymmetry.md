# Symmetries of the character `θ_π(f) = trace π(f)` on `C(G)`

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry`,
namespaces `Langlands.FiniteRankEnd` and `Langlands.HarishChandraSchwartz`.

The module proves general identities for the character
`schwartzCharacter hw hρ hT f = trace π(f)` of `SchwartzAction` (Waldspurger III.7). Here `G` is
a topological group with a compact open subgroup, `μ` a left invariant measure, `Ξ` and `σ`
weights with `hw : L2Weights μ Ξ σ`, and `ρ` an admissible representation with tempered
coefficients (`IsAdmissible ρ`, `HasTemperedCoefficients Ξ σ ρ`). The twist, complex
conjugation and smooth contragredient identities take the transformed test function `f'` as an
argument, together with a pointwise description of it, so they need no particular
multiplication, conjugation or inversion operators on `C(G)`. The invariance under conjugation
of the test function is stated with the two-sided translation `Space.translate`.

## Traces of finite-rank endomorphisms

- `FiniteRankEnd.trace_eq_sum_of_basis`: if the image of a finite-rank `T` lies in a
  finite-dimensional subspace `S` with basis `b`, and functionals `φ i` on the whole space
  restrict to the dual basis, then `trace T = Σ_i φ_i(T b_i)`.
- `FiniteRankEnd.exists_factorization`: a finite-rank endomorphism factors through some
  `Fin n → ℂ`.
- `FiniteRankEnd.conjSpace` turns a finite-rank endomorphism `T` of `V` into the same additive
  map on the conjugate space `ConjSpace V` (`Langlands.Representation.Unitary.ConjugateSpace`).
  `FiniteRankEnd.trace_conjSpace` proves `trace (conjSpace T) = conj (trace T)`. The proof
  factors `T = g ∘ f` through `Fin n → ℂ`. It then factors `conjSpace T` through the
  coordinatewise-conjugated maps `conjSpaceToCoord f` and `coordToConjSpace g`, and
  compares the diagonal matrix entries (`trace_eq_conj_of_coord`).

## Identities for `θ_π`

- `hasTemperedCoefficients_of_equiv`: tempered coefficients transfer along an equivalence.
- `comp_mem_smoothDual`: a smooth functional, pulled back along a linear map that intertwines
  the actions of an open subgroup, is smooth.
- `schwartzCharacter_eq_trace` is the basic comparison: if a linear equivalence
  `e : V₀ ≃ W` and a finite-rank `S` on `V₀` satisfy `e ∘ S = π'(f) ∘ e`, then
  `θ_{π'}(f) = trace S`. It follows from the conjugation invariance of the trace,
  `FiniteRankEnd.trace_conjugate`.
- `schwartzCharacter_eq_of_equiv`: equivalent representations have the same character. The
  hypothesis of the basic comparison is `schwartzAction_intertwining`.
- `schwartzCharacter_translate_conj`: for a right invariant measure,
  `θ_π(Space.translate ht g g f) = θ_π(f)`, where `Space.translate ht g g f` is
  `x ↦ f(g⁻¹ x g)`. The basic comparison is applied with `e = π(g)`, and the hypothesis is
  `schwartzAction_translate_conj`.
- `schwartzCharacter_twist`: for an equivalence `e : (twist χ ρ).Equiv ρ'`, with `χ : G →* ℂˣ`
  a character with open kernel, and `f'(x) = f(x) χ(x)`, `θ_{π'}(f) = θ_π(f')`. The two
  operators are compared through `ext_smoothDual`. A smooth functional `ℓ` of `ρ'` pulls back
  along `e` to a smooth functional of `ρ`: on the open kernel of `χ` the map `e` intertwines
  `ρ` with `ρ'`. Under the integral, `e(ρ(x) v) = χ(x)⁻¹ ρ'(x) e(v)`.
- `schwartzCharacter_conj`: for an equivalence `e : (ConjSpace.rep ρ).Equiv ρ'` and
  `f'(x) = conj (f x)`, `θ_{π'}(f) = conj θ_π(f')`. By `trace_conjSpace` the right side is the
  trace of `π(f')` on the conjugate space. The basic comparison is verified on each smooth
  functional `ℓ` of `ρ'`: it is turned into the smooth functional
  `u ↦ conj ℓ(e(u))` of `ρ`, and the integral is moved through `conj` by `integral_conj`.
- `schwartzCharacter_smoothContragredient`: for an inversion invariant measure, an equivalence
  `e : (smoothContragredient ρ).Equiv ρ'` and `f'(x) = f(x⁻¹)`, `θ_{π'}(f) = θ_π(f')`. The
  smooth contragredient is admissible
  (`isAdmissible_smoothContragredient_of_compact_cofinal`), so the left side is
  `θ_{π^∨}(f)`. Take a compact open `K` under which `f` is bi-invariant. Then `f` and `f'`
  are both left `K`-invariant, the second by the right invariance of `f`, so `π^∨(f)` has
  image in `(V^∨)^K` and `π(f')` has image in `V^K` (`schwartzAction_mem_fixedVectors`). Take
  a basis `b` of `V^K`. Its dual basis transported by the bijection
  `smoothDualFixedRestriction` gives a basis `B` of `(V^∨)^K`. Both traces are sums of the
  same pairings by `trace_eq_sum_of_basis`: on the contragredient side the pairing with `b_i`
  is evaluation through `smoothBidual`. The terms agree after the change of variables
  `x ↦ x⁻¹` (`integral_inv_eq_self`).

## Measures

- `L2Weights.isFiniteMeasureOnCompacts`: for continuous weights, a measure satisfying
  `L2Weights` is finite on compact sets. On a nonempty compact `K` the positive continuous
  function `Ξ² (1 + σ)^{-d}` has a positive minimum. Its integral is finite, so `μ K` is
  finite.
- `isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant`: on a second countable
  locally compact group, a left and right invariant measure finite on compact sets is
  invariant under inversion. It is a multiple of a Haar measure
  (`Measure.isMulLeftInvariant_eq_smul`); the zero case is trivial. Otherwise `μ.inv = c μ`,
  and applying inversion twice gives `c² = 1` on a compact set with nonempty interior, so
  `c = 1`.
- `isMulRightInvariant_of_modularCharacter_eq_one`: on a second countable locally compact
  group whose modular character `Measure.modularCharacter` is trivial, a left invariant
  measure finite on compact sets is right invariant. It is a multiple of `Measure.haar`, and
  right translation by `g` multiplies `Measure.haar` by the modular character at `g`
  (`Measure.modularCharacterFun_eq_haarScalarFactor` with
  `Measure.isMulLeftInvariant_eq_smul`), which is `1`.
- `isInvInvariant_of_modularCharacter_eq_one`: under the same hypotheses the measure is
  invariant under inversion, by the two previous lemmas.

Waldspurger's group is unimodular and his Haar measure is two-sided invariant and inversion
invariant. Here the right invariance and the inversion invariance are derived from left
invariance, finiteness on compact sets and the triviality of the modular character.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, III.7 (printed p. 273) for
`θ_π(f) = trace π(f)`, and VIII.2.2 (printed p. 322), where these identities are used for
induced representations.
[doi:10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082).
