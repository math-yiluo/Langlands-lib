# Weak parts of right-finite functions following a linear recurrence along a ray

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPartRecurrence`.

## Setting

For a group homomorphism `j : A →* M` from a commutative group, the module
`RationalOrbitPositiveConstantTerm` splits a function `φ : M → ℂ` that is right finite for
`j(A)` into its weak part `weakPart j φ`, which lies in the span of the joint generalized
eigenfunctions of the right translations by `j(A)` with unitary exponents, and its positive part
`positivePart j φ`, which lies in the span of those with non-unitary exponents. This module
gives three tools for this splitting: restriction to a coset `x j(A)`, the splitting of an
annihilating polynomial when `A = ℤ`, and a continuity criterion for the weak part of a family
of functions. In the criterion the values along a ray `x j(ℕ)` are, from a point on that may
depend on the parameter, matrix coefficients of endomorphisms of bounded dimension with a
spectral gap, and these matrix coefficients are continuous in the parameter beyond a common
index.

## Main results

* **Restriction to `x j(A)`.** `restrictAlong j x : (M → ℂ) →ₗ[ℂ] (A → ℂ)` sends `f` to
  `a ↦ f (x j(a))`. It intertwines the right translations by `j(a)` with those of `A` on itself
  (`restrictAlong_componentRightTranslation`). It maps each joint generalized eigenspace to the
  one with the same exponent (`restrictAlong_mem_jointGenEigenspace`), and hence the weak and
  positive exponent spaces of `j` to those of `MonoidHom.id A`. It also preserves right finiteness
  (`isRightFinite_restrictAlong`). For `f` in the sum of the weak and positive exponent spaces,
  `weakPart_restrictAlong` and `positivePart_restrictAlong` show that the weak and positive parts
  commute with the restriction:
  `weakPart (MonoidHom.id A) (restrictAlong j x f) = restrictAlong j x (weakPart j f)`.
  For right-finite `f` the pointwise forms are `weakPart_mul_apply_of_isRightFinite`,
  `positivePart_mul_apply_of_isRightFinite` (the value at `x j(a)` is the value at `a` of the
  weak or positive part of `b ↦ f (x j(b))`) and `weakPart_apply_of_isRightFinite` (the value at
  `x`).
* **Splitting an annihilator** (`aeval_weakPart_positivePart_eq_zero`). Let `j : ℤ →* M`
  (written multiplicatively) and let `S` be the right translation by `j(1)`. Suppose `φ` lies in
  the sum of the two exponent spaces and `pw(S) pp(S) φ = 0`, where `pw = ∏ (X - z)` has roots
  of modulus `1` and `pp = ∏ (X - z)` has roots of modulus different from `1`. Then
  `pw(S)` kills the weak part and `pp(S)` the positive part. The inputs are: an eigenfunction of
  `S` with eigenvalue `z ≠ 0` is a joint eigenfunction with exponent `n ↦ zⁿ`
  (`mem_jointGenEigenspace_of_eigen`), so it lies in the weak space if `|z| = 1` and in the
  positive space otherwise (`eigen_mem_weakExponentSpace`, `eigen_mem_positiveExponentSpace`).
  Both spaces are stable under polynomials in `S` (`aeval_mem_weakExponentSpace`,
  `aeval_mem_positiveExponentSpace`), and they are independent.
* **Tail uniqueness on `ℤ`** (`eq_zero_of_isRightFinite_of_tail`). A function on `ℤ` that is
  right finite and vanishes on a half-line `[N, ∞)` is zero. This is the case `C = [N, ∞)`,
  `S = {1}` of `eq_zero_of_eqOn_cone` in `RightFiniteUniqueness`. Polynomials in a right
  translation by an element of `H` preserve right finiteness for `H` (`isRightFinite_aeval`).
* **Continuity from a recurrence** (`continuous_weakPart_of_recurrence`). Let `F ω` be a family,
  indexed by a topological space, of functions on `M` that are right finite for `j(ℤ)`, and let
  `x ∈ M`. Suppose that for every `ω` the values `F ω (x j(n))`, `n ≥ N`, satisfy the linear
  recurrence `Σ_i q_{ω,i} F ω (x j(n + i)) = 0` of a monic polynomial `q_ω` of degree at most
  `d` whose roots have modulus `1` or at most `θ`, with `0 ≤ θ < 1`. Suppose also that each
  `ω ↦ F ω (x j(n))`, `n ≥ N`, is continuous. Then `ω ↦ weakPart j (F ω) x` is continuous.
* **A uniform threshold from a recurrence** (`eq_of_recurrence_of_eventuallyEq`). Let `s` be a
  right-finite function on `ℤ` and `g` a sequence that satisfies, for `n ≥ k`, the linear
  recurrence `Σ_i q_i g(n + i) = 0` of a polynomial `q` with `q(0) ≠ 0`. If `s(n) = g(n)` for all
  large `n`, then `s(n) = g(n)` for all `n ≥ k`.
* **Continuity from an eventual recurrence** (`continuous_weakPart_of_eventual_recurrence`). This
  is the conclusion of `continuous_weakPart_of_recurrence` when, for every `ω`, the values
  `F ω (x j(n))` agree with a sequence `g ω n` only for `n` beyond a bound depending on `ω`. Here
  `g ω` satisfies, for `n ≥ N`, the recurrence of a monic `q_ω` with `q_ω(0) ≠ 0`, of degree at
  most `d`, whose roots have modulus `1` or at most `θ < 1`. Each `ω ↦ g ω n`, `n ≥ N`, must be
  continuous.
* **Matrix coefficients satisfy a recurrence.** If `Tⁿ (q(T) v) = 0`, then `n ↦ ℓ (Tⁿ v)`
  satisfies the recurrence of `q` at `n` (`sum_coeff_mul_apply_pow_eq_zero`). For an endomorphism
  `T` of a finite-dimensional complex vector space `V`, `exists_recurrence_of_finiteDimensional`
  gives a monic `q` with `q(0) ≠ 0`, of degree at most `dim V`, whose roots are eigenvalues of
  `T`. Every matrix coefficient `n ↦ ℓ (Tⁿ v)` satisfies the recurrence of `q` for `n ≥ dim V`.
* **Continuity from compressions** (`continuous_weakPart_of_compression`, and the proposition
  `WeakPartCompressionContinuityStatement` with its proof `weakPartCompressionContinuity`). Let
  `F ω` be right finite for `j(ℤ)` and `x ∈ M`. Suppose that for every `ω` there are a complex
  vector space `V ω` of dimension at most `d`, an endomorphism `T_ω` of `V ω` whose eigenvalues
  have modulus `1` or at most `θ`, with `0 ≤ θ < 1`, a vector `v_ω` and a linear form `ℓ_ω`. They
  must satisfy `F ω (x j(n)) = ℓ_ω (T_ωⁿ v_ω)` for all `n` beyond a bound depending on `ω`.
  Suppose also that each `ω ↦ ℓ_ω (T_ωⁿ v_ω)`, `n ≥ N`, is continuous. Then
  `ω ↦ weakPart j (F ω) x` is continuous.

## Proofs

*Continuity from a recurrence.* Put `s_ω = restrictAlong j x (F ω)`, a right-finite function on
`ℤ`. By `aeval_rightFunctions_apply`, `q_ω(S) s_ω` at `n` is the recurrence sum, so it vanishes
for `n ≥ N`. Since `q_ω(S) s_ω` is right finite, tail uniqueness gives `q_ω(S) s_ω = 0`. Over
`ℂ` the monic `q_ω` is the product of the `X - z` over its roots. Splitting the roots by whether
`|z| = 1` writes `q_ω = pw₀ pp₀` (`exists_split_padding`). By the splitting of annihilators,
`pw₀(S)` kills the weak part of `s_ω` and `pp₀(S)` its positive part. Both have degree at most
`d`; the products `pw₀ (X - 1)^(d - deg pw₀)` and `pp₀ X^(d - deg pp₀)` are monic annihilators
of degree exactly `d`, with roots of modulus `1` and at most `θ` respectively. So the family `s_ω`
has uniform split annihilators (`HasUniformSplitAnnihilators`, module
`UniformExponentAnnihilators`), and `HasUniformSplitAnnihilators.continuous_weakPart_of_tail`
(module `WeakProjectionTailContinuity`) shows that `ω ↦ weakPart (MonoidHom.id ℤ) s_ω 1` is
continuous. Here the tail is `n ≥ N` and `s_ω(n) = F ω (x j(n))`. By
`weakPart_apply_of_isRightFinite` this is `ω ↦ weakPart j (F ω) x`.

*Uniform threshold.* Put `k' = max N k`, where `s(n) = g(n)` for `n ≥ N`. For `n ≥ k'` the
recurrence sum of `s` at `n` is that of `g`, which is `0`. So `q(S) s` vanishes on `[k', ∞)`,
and tail uniqueness gives `q(S) s = 0`: `s` satisfies the recurrence of `q` at every `n`. Then
`s(n) = g(n)` for `n ≥ k` follows by induction on `t` with `N ≤ n + t`. Subtracting the two
recurrences at `n` leaves `q(0) (s(n) - g(n))`, because the later terms agree by the induction
hypothesis, and `q(0) ≠ 0`.

*Continuity from an eventual recurrence.* By the uniform threshold, applied to the restriction of
`F ω` to `x j(ℤ)`, the values `F ω (x j(n))` equal `g ω n` for all `n ≥ N`. So they satisfy the
recurrence of `q_ω` for `n ≥ N` and are continuous in `ω`, and
`continuous_weakPart_of_recurrence` applies.

*Recurrence for matrix coefficients.* Over `ℂ` the characteristic polynomial `χ_T` is monic of
degree `dim V` (`LinearMap.charpoly_monic`, `LinearMap.charpoly_natDegree`) and is the product of
the `X - z` over its roots. Collect the roots `z ≠ 0` in a multiset `s₁` and the `m` roots equal
to `0` separately, so that `χ_T = Xᵐ q` with `q = ∏_{z ∈ s₁} (X - z)`. Then `q` is monic, of
degree at most `dim V`, `q(0) ≠ 0`, and its roots are eigenvalues
(`Module.End.hasEigenvalue_iff_isRoot_charpoly`). For `n ≥ dim V ≥ m`,
`Tⁿ q(T) = T^{n-m} χ_T(T) = 0` by Cayley–Hamilton (`LinearMap.aeval_self_charpoly`), so
`sum_coeff_mul_apply_pow_eq_zero` gives the recurrence. Removing the roots at `0` is what makes
`q(0) ≠ 0`, as the uniform threshold requires.

*Continuity from compressions.* Take `q_ω` from `exists_recurrence_of_finiteDimensional` for
`T_ω` and `g ω n = ℓ_ω (T_ωⁿ v_ω)`, with the threshold `max N d`. The degree of `q_ω` is at most
`dim V ω ≤ d`, its roots are eigenvalues of `T_ω`, and `g ω` satisfies its recurrence for
`n ≥ d`. Then `continuous_weakPart_of_eventual_recurrence` applies.

*Restriction.* `restrictAlong_mem_jointGenEigenspace` uses
`Module.End.commute_pow_left_of_commute` to move `(R_a - χ(a))ᵏ` across the restriction. The
weak-part identity follows from the uniqueness `weakPart_eq_of_mem`: the restriction of the weak
part lies in the weak space of `A`, and the restriction of the positive part lies in the positive
space.

## Provenance

The results are derived; none is stated in this form in the literature. The setting is
Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (J. Inst. Math. Jussieu 2
(2003)), §VI.2 (p. 299), and the proof of Proposition VI.4.1 (pp. 307–310). There the weak
constant term `φ^w_{P̄'}` of a coefficient of a tempered representation is integrated over an
orbit of unramified twists. By Lemma VI.2.1(ii) (p. 296) it is smooth in the twisting parameter.
This module isolates the algebraic part of a continuity argument. Its hypotheses are that along
a ray `x aⁿ`, for `n` large, the constant term is a matrix coefficient of an endomorphism of a
space of bounded dimension, with a spectral gap (eigenvalues of modulus `1` or at most `θ < 1`),
and that these matrix coefficients are continuous in the parameter. The separation of the weak
part then follows from `continuous_weakPart_of_tail`. Its proof compares two parameters `ω` and
`ω₀`: the products of their weak annihilators and of their positive annihilators (the latter
multiplied by `X^N`) give a projection polynomial for the difference of the two functions. This
polynomial depends on the pair, but its degree and the bound on its coefficients do not, and the
factor `X^N` makes it use only ray values with index between `N` and a common bound.
