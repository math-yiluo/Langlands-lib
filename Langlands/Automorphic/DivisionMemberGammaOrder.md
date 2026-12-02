# Orders of gamma factors of unitary representations of a local division algebra

Module `Langlands.Automorphic.DivisionMemberGammaOrder`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

Let `K` be a nonarchimedean local field of characteristic `0` with an absolute value normalized by
`q > 1` (`IsNormalizedAbs q absF`), `D` a central division algebra over `K` of reduced degree `n`,
`μ` an additive Haar measure on `D`, `ψ` a nontrivial unitary character of `K`, and `π` a
representation of `Dˣ` on a complex inner product space. Let `m₁` be such that `ψ(τ(y x)) = 1` for
`y ∈ lattice K D m₁` and `x ∈ lattice K D 0` (`exists_traceBicharacter_trivial`). The gamma factors
are those of `IsSimpleGammaFactor` (module `Langlands.Automorphic.DivisionMemberGammaFactor`), for
a set `C` of functions containing the coefficient `unitCoefficient π z z` of a vector `z ≠ 0` fixed
by a congruence subgroup.

## Orders at `0`

* `exists_eval_eq_zpow_orderAtZero_mul` in `DivisionGammaOrderAtZero`: near `0`, a nonzero rational function `R` is
  `x^(orderAtZero R)` times a function continuous and nonzero at `0`.
* `le_orderAtZero_of_norm_le`: if `|gam(q^(-t))| ≤ C |q^(-t)|^k` for all large real `t`, then
  `k ≤ orderAtZero gam`.
* `eventually_denom_eval_ne_zero`: the denominator of a rational function does not vanish at
  `q^(-t)` for large real `t` (finitely many roots, `t ↦ q^(-t)` injective).
* `norm_sum_le_of_vanish`: a Laurent sum `∑_{m ∈ I} b_m y^m` with `b_m = 0` for `m ≥ B` is at most
  `(∑ |b_m|) |y|^(B - 1)` for `|y| ≥ 1`.

## The core estimate

Take `a ≠ 0` in `lattice K D 1` of order at most `k`, where `z` is fixed by `unitLattice K D k`, and
the test function `Φ = 1_{1 + L} - 1_{a + L}`, `L = lattice K D (k + 1)` (module
`Langlands.Automorphic.DivisionMemberGammaTest`). Let `f = unitCoefficient π z z`.

* `testFunction_ne_zero_cases`: `Φ` is supported on `1 + L`, in the shell of order `0`, and on
  `a + L`, in the shell of order `ordD a ≥ 1`.
* `setIntegral_shell_zero_testFunction`: on the shell of order `0`, `Φ f = ⟪z, z⟫ 1_{1 + L}`, since
  `1 + L ⊆ unitLattice K D k` fixes `z`; so the shell integral is `⟪z, z⟫ μ(L) ≠ 0`.
* `setIntegral_shellWeight_eq`: the shell coefficients of the zeta integral are the shell integrals
  times a power of `q`.
* `one_sub_le_orderAtZero_core`: suppose `∫_{shell m} Φ̂(y) ⟪z, π(y⁻¹) z⟫ dμ(y) = 0` for all
  `m ≥ B`, `Φ̂ = simpleFourier ψ n μ Φ`. Then `1 - B ≤ orderAtZero gam`. The proof: by
  `hasShiftedSimpleZetaValue_of_shells`, `Z(Φ, s + (n-1)/2, f)` is the Laurent polynomial
  `R(X) = c₀ + c X^{ordD a}` with `c₀ = ⟪z, z⟫ μ(L)`, and `Z(Φ̂, s + (n-1)/2, f̌)` is a Laurent
  polynomial `R'` whose coefficients vanish from `B` on. `Φ̂` is Schwartz–Bruhat
  (`simpleFourier_testFunction_mem`), vanishes on `lattice K D m₁`
  (`simpleFourier_testFunction_eq_zero`) and the coefficients are integrable
  (`shellWeight_mem_schwartzBruhat`). The functional equation
  `R'(q^(-(1-t))) = gam(q^(-t)) R(q^(-t))`, with `R(q^(-t)) → c₀ ≠ 0` and
  `|R'(q^(-(1-t)))| ≤ S q^(1-B) |q^(-t)|^(1-B)`, gives
  `|gam(q^(-t))| ≤ (2 S q^(1-B) / |c₀|) |q^(-t)|^(1-B)` for large `t`.

## The two local bounds

* `one_sub_le_orderAtZero`: `1 - m₁ ≤ orderAtZero gam`. Here `B = m₁`: `Φ̂` vanishes pointwise on
  the shells of order at least `m₁`.
* `le_orderAtZero_of_no_fixed`: if moreover `π` is unitary and `z` lies in a `π`-invariant subspace
  `T` without nonzero vectors fixed by `unitLattice K D ℓ`, then `ℓ + 2 - m₁ ≤ orderAtZero gam`.
  Here `B = m₁ - ℓ - 1` and `k ≥ ℓ`: for `y` of order at least `B` and `u ∈ unitLattice K D ℓ`,
  `y (u - 1)` has order at least `m₁`, so `Φ̂(y u) = Φ̂(y)`
  (`simpleFourier_testFunction_mul_right`), and `setIntegral_shell_eq_zero` (module
  `Langlands.Automorphic.DivisionMemberGammaAverage`) makes the shell integrals vanish.

The constant `m₁` depends only on `D` and `ψ`, so both bounds are uniform in `π`, `z` and `gam`.

## Sources

The bounds are the content of the conductor criterion of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques* (1984), B.1.d, printed pp. 79–80
(retained source `bdkv-1984-representations-local-field`), for the multiplicative group of a
division algebra: the order of the gamma factor is bounded below, and a representation without
vectors fixed by `1 + 𝔓_D^{ℓ+1}` has a gamma factor of large order. DKV state the criterion
through the ε-factor of Godement–Jacquet (*Zeta Functions of Simple Algebras*, LNM 260, 1972,
Theorem 3.3); the proof here works directly with the functional equation for one test function
and does not use the local theory of Godement–Jacquet.
