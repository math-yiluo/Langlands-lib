# Regularized values of Levi integrals of two Eisenstein series vanish in general position

Module `Langlands.Global.AdelicEisensteinRegularizedPairingValueVanishingStatement`, namespace
`Langlands.Global`. It states one proposition,
`EisensteinRegularizedPairingValueVanishingStatement`, and proves nothing. Its imports, local
instances and local notation are those of
`Langlands.Global.AdelicEisensteinRegularizedPairingVanishingStatement` (see its Markdown).

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`).
  - §5.2, printed p.320: the regularized integral `∫^* φ ψ̄ = I(φ, ψ, T, 0)`, independent of `T`
    when `I` is holomorphic near `ω = 0`, is a `G(𝔸_f)¹`-invariant sesquilinear form.
  - §6, printed p.323: the proof of Proposition 5. Its first step ("The regularized integral, if
    defined, gives a `G(𝔸_f)¹`-invariant sesquilinear form on `Ind_{P(𝔸)}(π, λ) ×
    Ind_{P'(𝔸)}(π', λ')`. However, such a form does not exist (even locally) for `λ`, `λ'` in
    general position unless `P = P' = G`") is the content of this statement, for the Levi
    component `M_Q`.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, registered as `jacquet-lapid-rogawski-1999-periods`, cited by Lapid for the
  regularized integrals of §5.2. §12, printed p. 207, defines the regularized bilinear form
  `B_G`, gives the exponent condition for its definition, and states its invariance under
  `G(𝔸_f)` and its independence of `T`. Printed p. 208 defines the regularized integral over
  `P(F)\G(𝔸)¹` through the forms `B^1_{M_P}` on the Levi `M_P` and, for Eisenstein series,
  derives vanishing from the non-existence of an invariant pairing between the induced
  representations at generic parameters.

Provenance: derived. The proposition is the first step of Lapid's proof of Proposition 5,
transported to the Levi component `M_Q` of a standard parabolic subgroup `Q` and to the setting
of `EisensteinRegularizedPairingVanishingStatement`: relative Eisenstein series from
`Q_1, Q_2 ⊆ Q` to `Q`, integrated over `K`, at imaginary parameters, with the weighted Levi
integral and an explicit threshold for `T`.

## The statement

`EisensteinRegularizedPairingValueVanishingStatement` has the same binders and hypotheses as
`EisensteinRegularizedPairingVanishingStatement` (whose Markdown describes them in detail): the
group data, `K` with its four conditions, `rho`, `hsmooth`, `hcalc`; standard indices `SQ`,
`S₁`, `S₂` with `S₁, S₂ ⊆ SQ` and `S₁ ≠ SQ ∨ S₂ ≠ SQ`; forms `ψ_j ∈ 𝒜²_{Q_j}`; for every
presentation `t_j` of `Q_j` inside `Q`, a function `E_j` and a set `D_j` of complex parameters
of `Q_j`; linear coordinates `e_j` with `μ_j = i e_j(y_j)`; and the set `Y` of pairs with equal
`𝔞_G`-components. Each `λ ↦ E_j(λ)(g)` is meromorphic in coordinates on `D_j`, and `D_j` is a
holomorphy domain whose imaginary trace is open and dense in every real linear chart. On a
sufficiently regular intrinsic chamber, `E_j(λ)` is the absolutely summable relative
Eisenstein series `E^Q_{Q_j}(ψ_j, λ)`. At imaginary parameters in `D_j`, `E_j` is automorphic
on `Q`. The whole-axis conclusion of `RelativeEisensteinImaginaryContinuationStatement` gives a
sufficient instance of these hypotheses.

It asserts that there is a set `Z` of pairs such that `Y ∩ Z` is closed and
`Y ⊆ closure (Y ∖ Z)`, and for every compact set `C` of pairs there is `c₀` such that for every
`y ∈ C ∖ Z` with `μ_1 ∈ D_1` and `μ_2 ∈ D_2`, every Haar measure `μ_M` on `M_Q(𝔸)`, `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly
supported `β`, `x₁`, `x₂` with `E_j(μ_j)(a g) = a^{x_j} E_j(μ_j)(g)` for `a ∈ A_Q`, every
`T ∈ 𝔞_0` with `c₀ < α(T)` for every simple relative root `α`, and every `v ∈ ℂ` with

`HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ.1 μM T e β x₁ x₂ (E₁ μ_1) (E₂ μ_2) 0 v`,

`v = 0`. In words: wherever the function
`ω ↦ ∫_K I^{M_Q}(E_1(μ_1)(· k), E_2(μ_2)(· k), T, ω) dk` has a meromorphic continuation that is
holomorphic at `ω = 0`, its value there is `0`. The statement does not assert that such a
continuation exists.

## Relation to Lapid's proof

For each `k ∈ K`, the function `m ↦ E_j(μ_j)(m k)` on `M_Q(𝔸)` is `δ_Q(m)^{1/2}` times an
Eisenstein series on `M_Q` induced from `Q_j ∩ M_Q` and the square-integrable slice
`m ↦ δ_Q(m)^{-1/2} ψ_j(m k)` (`normalizedLeviValue`); the factor is one on `M_Q(𝔸)¹`. Since
`ψ_j` is `K`-finite, these slices lie in a finite-dimensional space, and we fix a finite basis
of it (as in `nestedLeviInducingProfiles`). The integrand of the weighted Levi integral at `k`
is then a finite linear combination, with coefficients continuous in `k`, of the truncated
integrals `I^{M_Q}(·, ·, T, ω)` of the Eisenstein series on `M_Q` attached to pairs of basis
slices. There are finitely many such slice pairings.

The mathematical argument behind the statement has three steps.

1. *Common generic definedness of the slice pairings.* For parameters in general position,
   each of the finitely many fixed slice pairings has a meromorphic continuation in `ω` that is
   holomorphic at `ω = 0` (the second step of Lapid's proof, discussed on the page of
   `EisensteinRegularizedPairingDefinedStatement`). The set `Z` of the statement is existentially
   quantified, so it may be chosen to contain every pair `(μ_1, μ_2)` at which one of these
   finitely many slice pairings fails to be defined. Definedness of the weighted average alone
   would not suffice: the poles of individual slice pairings could cancel in the average (the
   equal-weight average of `1/ω` and `-1/ω` is holomorphic at `0`).
2. *Vanishing of each slice value.* At such a pair, each regularized slice pairing is, for `T`
   beyond the threshold for `M_Q`, independent of `T` and gives an `M_Q(𝔸_f)¹`-invariant
   sesquilinear pairing between the representations of `M_Q(𝔸)` induced from `Q_1 ∩ M_Q` and
   `Q_2 ∩ M_Q` at the parameters `μ_1`, `μ_2`. If `Q_1 ≠ Q` or `Q_2 ≠ Q`, Lapid's first step
   shows that such a pairing vanishes for parameters in general position; `Z` also contains the
   pairs excluded there. So every regularized slice value is `0`.
3. *Averaging.* On the common region of absolute convergence in `ω`, the weighted average over
   `K` is the finite linear combination above of the slice integrals, with coefficients given
   by integrals over `K` of the coefficient functions. Hence the same combination of the
   continued slice pairings is a meromorphic continuation of the weighted average, holomorphic
   at `ω = 0`, and its value there is the average of the regularized slice values, namely `0`.
   The convergence region is a tube over a convex set (as in §5.2), so two meromorphic
   continuations agree wherever both are holomorphic; every value `v` in the sense of
   `HasRegularizedLeviTruncatedInnerProduct` is therefore `0`.

This is how Lapid (§7, printed p. 324) and Jacquet–Lapid–Rogawski (§12, printed pp. 207–208)
use the invariant pairing: it is applied to the Levi slices on their generic regularization
domain, and the integral over `K` comes afterwards. The reasons for the general-position set `Z`
(closed with empty interior in `Y`), the quantification over the central exponents `x_j` and the
threshold per compact set are explained in the Markdown of
`EisensteinRegularizedPairingVanishingStatement`.

Together with `EisensteinRegularizedPairingDefinedStatement`, the second step of Lapid's proof,
this statement gives `EisensteinRegularizedPairingVanishingStatement`; the theorem
`eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing` in
`Langlands.Global.AdelicEisensteinRegularizedPairingVanishingReduction` carries this out.

## Scope

Nothing is proved here. The statement concerns only values of continuations at `ω = 0`, at
imaginary parameters with `(μ_1, μ_2) ∉ Z`, `μ_1 ∈ D_1`, `μ_2 ∈ D_2`, and for `T` beyond the
threshold.
