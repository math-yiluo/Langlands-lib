# Local Godement–Jacquet gamma factors of the irreducible summands of `L²([G'])`

Module `Langlands.Automorphic.DivisionMemberGammaFactor`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. The module contains definitions only and proves nothing
about them.

The module expresses, for a subspace `T` of `L²([G'])` and a finite place `w`, the local
functional equation of Godement–Jacquet (1972, Theorem 3.3) for the coefficients of `T` at `w`.
A rational function `gam` of `q_w^(-s)` satisfying it is called a local gamma factor of `T` at
`w` (`IsMemberGammaFactor`). It also defines the order `orderAtZero` of a rational function at
`q^(-s) = 0`. These objects serve the order argument of the Corollary of
Deligne–Kazhdan–Vignéras 1984, B.1.e, for the group `GL(1, A)`.

| Declaration | Kind | Source |
| --- | --- | --- |
| `reducedNormPower` | definition | GJ §3, printed p. 30 (powers of the absolute value of `ν(x)`) |
| `reducedTraceOf` | definition | GJ §3, printed p. 29 (reduced trace `τ`, if `(n : F) ≠ 0`) |
| `simpleZetaIntegrand` | definition | GJ (3.2), printed pp. 29–30 |
| `simpleZetaIntegral` | definition | GJ (3.2), printed pp. 29–30 |
| `simpleZetaShift` | definition | GJ Theorem 3.3, printed p. 30 |
| `HasShiftedSimpleZetaValue` | definition | GJ Theorem 3.3 (1)–(2), printed p. 30 |
| `simpleFourier` | definition | GJ (3.1), printed p. 29 (if `(n : F) ≠ 0`) |
| `IsSimpleGammaFactor` | definition | GJ Theorem 3.3 (4), printed p. 31 |
| `orderAtZero` | definition | internal |
| `placeUnitChart` | definition | internal |
| `IsPlaceSmooth` | definition | internal |
| `placeCoefficient` | definition | internal |
| `memberCoefficients` | definition | internal |
| `IsMemberGammaFactor` | definition | GJ Theorem 3.3, for the component at `w` |

## The local theory (Godement–Jacquet, §3)

Let `F` be a nonarchimedean local field with module `|·|` and residue cardinality `q`, and `M` a
central simple `F`-algebra (printed p. 29): the algebra of `m × m` matrices over a central
division algebra over `F` of degree `d`, so that `M` has rank `n²` over `F` with `n = m d`.
(Printed p. 29 writes the rank of the division algebra as `r²` and `n = m r`; the sign in
Theorem 3.3 (4) on printed p. 31 is printed with `d` for this degree.) Godement–Jacquet write
`ν` for the reduced norm and `τ` for the reduced trace of `M`. For a nontrivial additive
character `ψ` of `F` the Fourier transform of a Schwartz–Bruhat function `Φ` on `M` is (3.1)
`Φ̂(x) = ∫_M Φ(y) ψ(τ(x y)) dy`, with `dy` self-dual. A coefficient of an admissible
representation `π` of `G = Mˣ` is a function `f(g) = ⟨π(g) v, ṽ⟩`, and `f̌(g) = f(g⁻¹)` is a
coefficient of the contragredient `π̌`. The zeta integral (3.2) is
`Z(Φ, s, f) = ∫_G Φ(x) f(x) |ν(x)|^s d^×x`. The module of `M` is `|ν(x)|ⁿ` (printed p. 30), so
`d^×x = dx / |ν(x)|ⁿ` is a Haar measure of `G`.

Theorem 3.3 (printed pp. 30–31), for an irreducible admissible `π`:

1. the integrals `Z(Φ, s, f)` and `Z(Φ, s, f̌)` converge absolutely on a right half-plane;
2. `Z(Φ, s + (n − 1)/2, f) = Ξ(Φ, s, f) L(s, π)` and
   `Z(Φ, s + (n − 1)/2, f̌) = Ξ̃(Φ, s, f̌) L(s, π̌)`, where `Ξ` and `Ξ̃` are polynomials in `q^(-s)`
   and `q^s`;
3. some finite sum of the `Ξ(Φ_i, s, f_i)` is a nonzero constant;
4. there is `ε(s, π, ψ)`, a constant times a power of `q^(-s)`, such that for every `Φ` and every
   coefficient `f` of `π`

   `Ξ(Φ̂, 1 − s, f̌) = (−1)^{m(d−1)} ε(s, π, ψ) Ξ(Φ, s, f)`.

   The left side, printed `Ξ`, is the polynomial `Ξ̃` of (2) for the coefficient `f̌` of `π̌`.

Multiplying (4) by `L(1 − s, π̌)` and using (2) gives

`Z(Φ̂, 1 − s + (n − 1)/2, f̌) = γ(s) Z(Φ, s + (n − 1)/2, f)`,
`γ(s) = (−1)^{m(d−1)} ε(s, π, ψ) L(1 − s, π̌) / L(s, π)`.

Here `Φ̂` is taken for the self-dual measure. The sign `(−1)^{m(d−1)}` is `1` when `M` is a
matrix algebra over `F` (`d = 1`) and is `−1` for a quaternion division algebra (`m = 1`,
`d = 2`). It is a nonzero constant, so it does not change orders at `q^(-s) = 0`.

## Definitions on an algebra `B` over a field `F`

`B` is a ring with an `F`-algebra structure. `absF : F → ℝ` is an absolute value of `F` and
`n : ℕ` the degree.

* `reducedNormPower absF n x s = |N_{B/F}(x)|^(s / n)` (complex power of a nonnegative real),
  where `N_{B/F}(x) = LinearMap.det (LinearMap.mulLeft F x)` is the determinant of left
  multiplication by `x`. For a central simple algebra of degree `n`, `N_{B/F} = νⁿ`, so this is
  `|ν(x)|^s`. Determinants of left multiplication are used because Mathlib's `Algebra.norm`
  requires a commutative algebra.
* `reducedTraceOf n x = n⁻¹ · Tr_{B/F}(x)`, with `Tr_{B/F}(x)` the trace of left multiplication.
  For a central simple algebra of degree `n`, `Tr_{B/F} = n τ`. So if `(n : F) ≠ 0`, for instance
  if `F` has characteristic `0`, this is the reduced trace `τ(x)`. If the characteristic of `F`
  divides `n`, then `(n : F)⁻¹ = 0` in Lean and `reducedTraceOf n` is identically `0`, while `τ`
  is not: on `M₂(F₂((t)))` with `n = 2`, `τ(E₁₁) = 1`. The algebras `E_w ⊗[E] A` of the second
  part are over completions of a number field, which have characteristic `0`.
* `simpleZetaIntegrand absF n Φ f s x = Φ(x) f(x) |ν(x)|^(s − n)` and, for a measure `meas` on
  `B`, `simpleZetaIntegral absF n meas Φ f s = ∫ Φ(x) f(x) |ν(x)|^(s − n) d meas(x)` (Bochner
  integral). For an additive Haar measure `meas`, `d meas / |ν|ⁿ` is a multiplicative Haar
  measure, so this is `Z(Φ, s, f)` for that measure.
* `simpleZetaShift n = (n − 1)/2`.
* `HasShiftedSimpleZetaValue q absF n meas Φ f R`: for some real `a`, the integrand of
  `Z(Φ, s + (n − 1)/2, f)` is integrable for `Re s > a`, and
  `s ↦ Z(Φ, s + (n − 1)/2, f)` has the rational continuation `R` in `q^(-s)`
  (`Langlands.RankinSelberg.HasRationalContinuation`: on some right half-plane the denominator
  of `R` does not vanish at `q^(-s)` and the integral equals `R(q^(-s))`).
* `simpleFourier ψ n meas Φ y = ∫ Φ(x) ψ(reducedTraceOf n (y x)) d meas(x)`. When
  `(n : F) ≠ 0`, `reducedTraceOf n = τ`, and since `τ(y x) = τ(x y)` this is (3.1) for the
  measure `meas`. When the characteristic of `F` divides `n` it is not (3.1): the character
  value is `1` and the function is constant.
* `IsSimpleGammaFactor q absF n ψ meas C gam`: for every Schwartz–Bruhat function `Φ` on `B`
  (`SchwartzBruhat B`), every `f ∈ C` and all rational functions `R`, `R'` such that
  `HasShiftedSimpleZetaValue … Φ f R` and `HasShiftedSimpleZetaValue … Φ̂ f̌ R'` hold, with
  `f̌(x) = f(Ring.inverse x)`, the relation
  `Langlands.RankinSelberg.GammaFunctionalEquation q 1 0 gam R R'` holds: for every `s` at which
  the denominators of `R` and `gam` do not vanish at `q^(-s)` and that of `R'` does not vanish
  at `q^(-(1 − s))`, `R'(q^(-(1 − s))) = gam(q^(-s)) R(q^(-s))`. For `(n : F) ≠ 0` this is GJ's
  functional equation, read as above with `gam(q^(-s)) = γ(s)`: the left side is the continued
  dual integral `Z(Φ̂, 1 − s + (n − 1)/2, f̌)`.
* `orderAtZero R = natTrailingDegree (num R) − natTrailingDegree (denom R)`: the order of the
  rational function `R` at `X = 0`. A nonzero `R` is `X ^ orderAtZero R` times a rational function
  defined and nonzero at `0`.

The Haar measure enters both the Fourier transform and the zeta integrals. Replacing `meas` by
`c · meas` multiplies `Z(Φ, s, f)` by `c` and `Z(Φ̂, s, f̌)` by `c²`, so a gamma factor is
multiplied by `c`. GJ use the self-dual measure. For the measure `c` times the self-dual one the
gamma factor is `c (−1)^{m(d−1)} ε(s, π, ψ) L(1 − s, π̌) / L(s, π)`, and its order at
`q^(-s) = 0` is that of `ε(s, π, ψ) L(1 − s, π̌) / L(s, π)`.

## Definitions for the summands of `L²([G'])`

Let `E` be a number field, `A` a finite-dimensional `E`-algebra with unit group scheme
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `hG'` its connected reductivity and
`w` a finite place. `L²([G'])` is `Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')` with
the right regular representation
`R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`, as in
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`.
`PlaceGroupPoints E G' (.inr w)` is `G'(E_w)`, included in `G'(𝔸_E)` by
`AdelicGroupPoints.ofPlace E G' (.inr w)`.

* `placeUnitChart w : G'(E_w) ≃* (E_w ⊗[E] A)ˣ` is
  `FiniteAlgebraUnits.affinePointsEquiv` at the completion `placeCompletion E (.inr w)`.
* `IsPlaceSmooth hG' w x`: some open subgroup `K` of `G'(E_w)` fixes `x` under
  `R'(ofPlace (.inr w) b)`, `b ∈ K`.
* `placeCoefficient hG' w y z : E_w ⊗[E] A → ℂ` is
  `x ↦ ⟪y, R'(ofPlace (.inr w) (placeUnitChart⁻¹ x)) z⟫` at a unit `x`, and `0` at a non-unit.
* `memberCoefficients hG' w T` is the set of the functions `placeCoefficient hG' w y z` with
  `y, z ∈ T` smooth at `w`. These are matrix coefficients of the right action `R'` on all of
  `L²([G'])`, formed from vectors of `T`; `T` is any submodule and need not be invariant. When
  `T` is closed and invariant under `G'(E_w)`, as in the next section, they are coefficients of
  the representation of `G'(E_w)` on `T`.
* `IsMemberGammaFactor hG' w ψ n T gam`: give `B = E_w ⊗[E] A` its module topology over `E_w` and
  the Borel σ-algebra. Then for some additive Haar measure `meas` on `B`,
  `IsSimpleGammaFactor q_w |·|_w n ψ meas (memberCoefficients hG' w T) gam` holds, where
  `q_w = (CompletionPadic.topologicalData w).residueCardinality` and
  `|·|_w = (CompletionPadic.topologicalData w).normalizedAbs` is the normalized absolute value
  of `E_w`.

## Why these are Godement–Jacquet's gamma factors

Let `A` be a central simple algebra of degree `n` and `T` an irreducible closed invariant
subspace of `L²([G'])`, so `T ≅ T_∞ ⊗̂ T_w ⊗̂ T^{∞,w}` as a representation of
`G'(E_∞) × G'(E_w) × G'(𝔸_E^{∞,w})` (Getz–Hahn, Theorems 6.6.1 and 5.7.1). A vector of `T`
fixed by an open subgroup `K` of `G'(E_w)` lies in `T_w^K ⊗̂ (T_∞ ⊗̂ T^{∞,w})`, and `T_w^K` is
finite-dimensional. So for `y`, `z ∈ T` smooth at `w`, the function `x ↦ ⟪y, R'(x) z⟫` on
`G'(E_w)` is a finite linear combination of coefficients `x ↦ ⟪e, T_w(x) e'⟫` of `T_w`. Each such
coefficient is `ṽ(T_w(x) e')` for the smooth vector `ṽ = ⟪e, ·⟫` of the contragredient.
Conversely, every coefficient of `T_w` is itself a member coefficient, by taking `y = e ⊗ u` and
`z = e' ⊗ u` with `‖u‖ = 1`. These two inclusions show that `memberCoefficients hG' w T` and
the coefficients of `T_w`, viewed on `B` and extended by `0` off `Bˣ`, have the same linear
span. The zeta integrals of all these coefficients converge on a common right half-plane and
have rational continuations (GJ Theorem 3.3 (1)–(2)), and they are linear in the coefficient.
So `gam` satisfies the functional equation for `memberCoefficients hG' w T` exactly when it
satisfies it for the coefficients of `T_w`. Write `B = M_m(D)` with `D` a central division algebra of
degree `d` over `E_w`. Since `E_w` has characteristic `0`, the Fourier transform is (3.1). If the
Haar measure of `IsMemberGammaFactor` is `c` times the self-dual measure for `ψ`, a gamma factor
`gam` of `T` at `w` is, as a function of `q_w^(-s)`,

`gam(q_w^(-s)) = c (−1)^{m(d−1)} ε(s, T_w, ψ) L(1 − s, T̃_w) / L(s, T_w)`.

It is determined by `T` and the measure because some zeta integral is nonzero (Theorem 3.3 (3)).

### Relation with DKV B.1.e

DKV (B.1.e, printed p. 80) attach to an automorphic representation `π` of `GL(m, D)` over a
global field the Euler products `L(s, π) = ∏_v L(s, π_v)` and `ε(s, π) = ∏_v ε(s, π_v, ψ_v)`,
with `ε(s, π_v, ψ_v) = c_v q_v^{−s m_v}`, and write the global functional equation as
`L(s, π) = ε(s, π) L(1 − s, π̌)`. Their Lemma compares the `L`- and `ε`-factors on a finite set
of places, and the proof of their Corollary (printed p. 81) takes the exponents `m_v` of the
`ε`-factors. DKV do not use gamma factors. The gamma factor here is the multiplier that carries
the zeta integral at `s` to the dual integral at `1 − s`: up to the sign and the measure constant
it is `ε(s, π_v, ψ_v) L(1 − s, π̌_v) / L(s, π_v)`, the local factor of
`ε(s, π) L(1 − s, π̌) / L(s, π)`, which DKV's equation sets equal to `1`. With
`X = q^(-s)`, `ε(s, π_v, ψ_v)` has order `m_v` at `X = 0`. `1 / L(s, π_v)` is a polynomial in
`X` with constant term `1`. If `L(s, π̌_v) = 1 / P(X)` with `P(0) = 1`, then
`L(1 − s, π̌_v) = 1 / P(q⁻¹ X⁻¹)` has order `deg P`. So `orderAtZero` of a gamma factor is
`m_v + deg P`, the `ε`-exponent of DKV plus the degree of `L(s, π̌_v)⁻¹` in `q^(-s)`.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). §3, printed p. 29: the setting, the reduced trace, the Fourier transform (3.1) and
  coefficients. Printed p. 30: the zeta integral (3.2), the module `|ν(x)|ⁿ` and Theorem 3.3
  (1)–(3). Printed p. 31: Theorem 3.3 (4), the functional equation.
* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.e, printed pp. 80–81: the Lemma (p. 80) compares local `L`- and
  `ε`-factors, and the proof of the Corollary (p. 81) uses the exponents of the `ε`-factors. The
  multiplier defined here and its order are derived in the subsection "Relation with DKV B.1.e".
* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Theorem 5.7.1 (Flath),
  printed p. 152; Theorem 6.6.1, printed p. 170.
