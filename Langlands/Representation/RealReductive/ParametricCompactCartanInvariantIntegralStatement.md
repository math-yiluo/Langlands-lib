# The invariant integral of a smooth family on a compact Cartan subgroup

`Langlands.RealReductive.ParametricCompactCartanInvariantIntegralStatement` is the parametric
form of Harish-Chandra's regularity theorem for the invariant integral on a compact Cartan
subgroup (Wallach 1988, Theorem 7.4.6, with Bouaziz 1994, condition I2). Its inputs are smooth
families `a ↦ u_a` of Schwartz functions. Its conclusions are that the invariant integrals
`F_{u_a}` depend smoothly on the pair `(x, a)`, satisfy the seminorm bounds of Theorem 7.4.6 in
every derivative in `a`, and extend jointly smoothly across the walls of the compact roots.
Wallach 1988, 7.4.10, applies the theorem to such families: the constant terms `u_Y` of a
Schwartz function along a parabolic subgroup, which depend on the split coordinate `Y`.

For a constant family `a ↦ f` the statement is `CompactCartanInvariantIntegralStatement`, with
the same seminorm bounds; `CompactCartanInvariantIntegralOfParametricStatement` states this
implication.

## Setting

The setting is that of `CompactCartanInvariantIntegralStatement` (the module
`Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement`).
`R : RealReductiveGroup 𝔸 G` has connected real points. `𝔥` is an elliptic Cartan subalgebra,
so that the Cartan subgroup `T = R.cartanSubgroup 𝔥` of `⁰G = R.zeroGroup` is compact. `P` is a
positive system, `d` a choice of Iwasawa coordinates (which fixes the Schwartz seminorms), and
`μ`, `μH` are Haar measures on `⁰G` and `T`. `ν` is a measure on `T\⁰G` compatible with them.
The invariant integral `F_f = R.invariantIntegral 𝔥 P ν f` is a function on the ρ-cover
`T̃ = R.rhoCover 𝔥 P`.

The family is a function `u : V → ⁰G → ℂ` on a finite-dimensional real normed space `V`. It
satisfies three hypotheses:

- **Joint smoothness.** For every `g ∈ ⁰G` and `a ∈ V`, the function
  `(X, a') ↦ u_{a'}(g exp X)` on `⁰𝔤 × V` (`R.zeroGroupLieAlgebra × V`) is smooth at `(0, a)`.
- **Schwartz derivatives.** For every `k`, every `w ∈ V^k` and every `a`, the function
  `g ↦ D^k_a u(g)(w)` is in `𝒞(⁰G)` (`schwartzSpace d`). Here `D^k_a u(g)(w)` is the `k`-th
  derivative of `a' ↦ u_{a'}(g)` at `a`, evaluated at `w` (`iteratedFDeriv ℝ k`).
- **Locally uniform bounds.** For every `k`, `w`, every Schwartz seminorm
  `schwartzDerivativeSeminorm d left right s` and every `a₀`, the seminorms of
  `g ↦ D^k_a u(g)(w)` are bounded by a constant for all `a` near `a₀`.

## Conclusions

Each of the three clauses quantifies over all families `(V, u)` satisfying the three hypotheses.
Smoothness of a function `E : T̃ → V → ℂ` on a set `S ⊆ T̃` *jointly in the parameter* means: for
every `x ∈ S` and every `a₀ ∈ V`, the function `(Y, a) ↦ E(x exp~ Y, a)` is smooth at `(0, a₀)`.
Here `Y` runs over `𝔥 ∩ ⁰𝔤` (`cartanZeroLieAlgebra`), and `x exp~ Y` is the lifted exponential
curve `rhoCoverCurve`, read through `rhoCoverExtend` as in the predicate `IsRhoCoverSmoothOn` of
`InvariantIntegralRegularityStatement`. The *derivative identity* for `E` says: for every regular
`x ∈ T̃'` (`rhoCoverRegularSet`), every `k`, `w ∈ V^k` and `a`, the `k`-th derivative of
`a ↦ E(x, a)` at `a`, evaluated at `w`, is the invariant integral `F_{D^k u(w)}(x)` of
`g ↦ D^k_a u(g)(w)`. For `k = 0` it says `E(x, a) = F_{u_a}(x)`.

- (i) **Joint smoothness on `T̃' × V`.** Some `E : T̃ → V → ℂ` is smooth on `T̃'` jointly in the
  parameter and satisfies the derivative identity.
- (ii) **Seminorm bounds.** For every word `word` of derivatives along `𝔥 ∩ ⁰𝔤` and every
  weight `r ≥ 0` there are a constant `C` and finitely many Schwartz seminorms
  `schwartzDerivativeSeminorm d xᵢ yᵢ sᵢ`, chosen before the family, with the following
  property. For every family `(V, u)`, every `E` as in (i), every `k`, `w ∈ V^k` and `a`,
  `sup_{T̃'} (1 + σ)^r |∂(word) D^k_a E(·, a)(w)| ≤ C ∑ᵢ p_{xᵢ, yᵢ, sᵢ}(g ↦ D^k_a u(g)(w))`.
  The left side is `rhoCoverSchwartzSeminorm` of `x ↦ D^k_a E(x, a)(w)`.
- (iii) **Joint extension across the walls of the compact roots.** Some `E : T̃ → V → ℂ` is
  smooth on `T̃_{In-reg}` (`rhoCoverNoncompactRegularSet`) jointly in the parameter and satisfies
  the derivative identity. `T̃_{In-reg}` is the set of points at which no root character `ξ_α` of
  a noncompact imaginary root `α ∈ P` takes the value `1`; it contains `T̃'`.

For each fixed `a`, the function `E(·, a)` of (iii) is a function as in clause (iii) of
`CompactCartanInvariantIntegralStatement` for `f = u_a`. The bounds (ii) are those of clause
(ii) of that statement, applied to `f = D^k_a u(·)(w)`.

**The constant family.** Let `f ∈ 𝒞(⁰G)` and let `u_a = f` for all `a` in a one-point space
`V`. The derivatives `D^k_a u(·)(w)` are `f` for `k = 0` and `0` for `k > 0`, so the three
hypotheses hold. A function `E` on `T̃` gives the function `(x, a) ↦ E(x)`, and the invariant
integral of `0` is `0`. With `k = 0` the three clauses become the three clauses of
`CompactCartanInvariantIntegralStatement`, with the same constants and seminorms in (ii).

## Sources and how they give the statement

Wallach 1988, Theorem 7.4.6 (2), printed p. 247, states that `f ↦ F_f^T` extends to a continuous
map from `𝒞(G)` to the space `B(T')` of smooth functions on `T'` all of whose derivatives are
bounded. The extension is `F_f^T` itself (see the page of `CompactCartanInvariantIntegralStatement`).
The hypotheses on `u` make `a ↦ u_a` a smooth map from `V` to the Fréchet space `𝒞(⁰G)`:

- By the joint smoothness hypothesis, derivatives along `⁰𝔤` on either side commute with
  derivatives in `a`. A left derivative at `g` is a right derivative along `Ad(g⁻¹)X`.
- By Taylor's formula in `a` with integral remainder, each seminorm of
  `D^k u_{a+h} − D^k u_a − D^{k+1} u_a(h)` is at most `|h|²` times a bound of the
  `(k+2)`-th derivatives near `a`. That bound is given by the locally uniform bounds.

For each `n`, the bounds of Theorem 7.4.6 (2) on the derivatives of order `≤ n` of `F_f` involve
finitely many Schwartz seminorms. Normed by their sum (together with the weighted supremum of
`|f|`), the Schwartz space is a normed space `W_n`, the map `f ↦ F_f`, read in a chart of `T̃'`,
is bounded from `W_n` with its derivatives of order `≤ n`, and `a ↦ u_a` is a `C^n` map into
`W_n`. The analysis statement `Langlands.Analysis.BoundedLinearImageSmoothFamilyStatement` (a
bounded linear map applied to a `C^n` family gives a jointly `C^n` function, with derivatives in
the parameter given by the map applied to the derivatives of the family) then gives clause (i):
`(x, a) ↦ F_{u_a}(x)` is jointly smooth on `T̃'`, and its derivatives in `a` are the invariant
integrals of the derivatives of `u` in `a`. Clause (ii) is Theorem 7.4.6 (2) for
`f = D^k_a u(·)(w)`, as `x ↦ D^k_a E(x, a)(w)` is `F_f` on `T̃'`. The same argument, applied to
the extension of `F_f` across the walls of the compact roots (Bouaziz 1994, §3.2, condition I2,
printed pp. 579–580; clause (iii) of `CompactCartanInvariantIntegralStatement`), gives clause
(iii): joint smoothness on `T̃_{In-reg}`.

Wallach 1988, 7.4.10, printed pp. 249–250, reduces the invariant integral on an arbitrary Cartan
subgroup `H = TA` to the compact Cartan subgroup `T` of a Levi factor `⁰M`. It applies Theorem
7.4.6 there to the family `u_a` of constant terms, which depends on `a ∈ A`. Smoothness of
`F_f^H` along `A` is then smoothness of `F_{u_a}^T` in the parameter `a`. That is this statement
with `V = 𝔥 ∩ 𝔭 ∩ ⁰𝔤`.

This module states the theorem and does not prove it.

Sources: Wallach, *Real Reductive Groups I* (1988), Theorem 7.4.6, printed p. 247, and 7.4.10,
printed pp. 249–250 (source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`); Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), §3.2, condition I2, printed pp. 579–580
(source `bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`).
