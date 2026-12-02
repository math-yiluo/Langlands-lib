# Zeta data of a representation of the unit group of a simple algebra

Module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData`, namespace
`Langlands.GodementJacquet.SimpleAlgebra`. It contains two definitions and no theorems.

* `simpleCoefficients π` is the complex span of the coefficients of a representation `π` of
  `Bˣ`, each function extended by zero to the algebra `B`.
* `HasSimpleZetaData q absF n ψ π` says that the zeta integrals of these coefficients converge
  on right half-planes, are rational functions of `q^(-s)`, and satisfy one functional
  equation with a nonzero gamma factor. These are consequences of the assertions (1), (2) and
  (4) of Godement–Jacquet (1972), Theorem 3.3: the half-plane of convergence may depend on the
  test function and the coefficient, and the rational continuations are given individually,
  without the Euler factors of the source.

## Setting and notation

The notation is that of the module `Langlands.Automorphic.DivisionMemberGammaFactor`; its page
explains it in full.

* `B` is a ring with an `F`-algebra structure, a topology and a σ-algebra; in applications it
  is a central simple algebra of dimension `n²` over a nonarchimedean local field `F` of
  characteristic `0`, with its module topology and Borel σ-algebra. `π : Representation ℂ Bˣ V` is a complex representation
  of the unit group.
* `biSmoothMatrixCoefficients π` (module `Langlands.Representation.GodementJacquet.Zeta`) is the
  complex span of the functions `g ↦ ℓ(π(g) v)` on `Bˣ`, with `v` a smooth vector of `π` and `ℓ`
  a smooth linear form on `V` (a linear form fixed by an open subgroup under the dual action).
* `HasShiftedSimpleZetaValue q absF n meas Φ f R` (module
  `Langlands.Automorphic.DivisionMemberGammaFactor`): for some real `a` the integrand of
  `Z(Φ, s + (n − 1)/2, f) = ∫ Φ(x) f(x) |ν(x)|^(s + (n − 1)/2 − n) d meas(x)` is integrable for
  `Re s > a`, and the integral has the rational continuation `R` in `q^(-s)`: on some right
  half-plane the denominator of `R` does not vanish at `q^(-s)` and the integral equals
  `R(q^(-s))`. Here `|ν(x)|` is computed from the determinant of left multiplication.
* `simpleFourier ψ n meas Φ y = ∫ Φ(x) ψ(τ(y x)) d meas(x)` is the Fourier transform with
  respect to `τ = reducedTraceOf n`, `n⁻¹` times the trace of left multiplication, the
  character `ψ` and the measure `meas`. For a central simple algebra of degree `n` with
  `(n : F) ≠ 0`, for instance in characteristic `0`, `τ` is the reduced trace and this is the
  transform (3.1) of Godement–Jacquet; when the characteristic of `F` divides `n`, `τ = 0`.
* `GammaFunctionalEquation q 1 0 gam R R'` (module
  `Langlands.Representation.RankinSelberg.GammaFactor`, with the spectral point `q^(-s)` of
  `Langlands.Representation.RankinSelberg.RationalContinuation`): for every `s` at which the
  denominators of `R` and `gam` do not vanish at `q^(-s)` and that of `R'` does not vanish at
  `q^(-(1 − s))`, `R'(q^(-(1 − s))) = gam(q^(-s)) R(q^(-s))`.

## The definitions

`simpleCoefficients π : Set (B → ℂ)` is the set of `f : B → ℂ` such that

* the restriction `u ↦ f u` of `f` to `Bˣ` lies in `biSmoothMatrixCoefficients π`, and
* `f x = 0` for every `x ∈ B` that is not a unit.

So `simpleCoefficients π` consists of the extensions by zero to `B` of the elements of the
complex span of the coefficients `g ↦ ℓ(π(g) v)` of `π`, which are the individual coefficients
of Godement–Jacquet (printed p. 29). The span is in general larger than the set of individual
coefficients, also for irreducible admissible representations. Let `π` be an irreducible
representation on `ℂ²`; by Burnside's theorem the operators `π(g)` span `M₂(ℂ)`. (Such
admissible representations exist for the units of the quaternion division algebra over `ℚ₂`:
its unit group has an open normal subgroup with quotient isomorphic to the symmetric group
`S₃`, and the two-dimensional irreducible representation of `S₃` gives one.) The
character `g ↦ tr π(g)` is the sum of two diagonal coefficients, but it is not of the form
`ℓ(π(g) v)`: otherwise `tr A = ℓ(A v)` for every `A ∈ M₂(ℂ)`, so the identity would be the
rank-one operator `w ↦ ℓ(w) v`. The set is meant as
the argument `C` of `IsSimpleGammaFactor` (module
`Langlands.Automorphic.DivisionMemberGammaFactor`).

`HasSimpleZetaData q absF n ψ π : Prop` says: there are `gam : RatFunc ℂ` with `gam ≠ 0` and an
additive Haar measure `meas` on `B` such that for every Schwartz–Bruhat function `Φ` on `B`
(`SchwartzBruhat B`) and every `f ∈ simpleCoefficients π` there are `R R' : RatFunc ℂ` with

1. `HasShiftedSimpleZetaValue q absF n meas Φ f R`;
2. `HasShiftedSimpleZetaValue q absF n meas (simpleFourier ψ n meas Φ) f̌ R'`, where
   `f̌(x) = f(Ring.inverse x)`: on a unit `x` this is `f` evaluated at the unit inverse `x⁻¹`.
   If `x` is not a unit, then `Ring.inverse x = 0`, and `0` is not a unit either (otherwise `B`
   would be the zero ring, in which every element is a unit), so `f̌(x) = f(0) = 0` for
   `f ∈ simpleCoefficients π`;
3. `GammaFunctionalEquation q 1 0 gam R R'`.

The order of the quantifiers matters: one gamma factor `gam` and one measure serve all `Φ` and
all `f`. The rational functions `R` and `R'` and the half-planes of convergence depend on `Φ`
and `f`. When `1 < q`, as for the residue cardinality of a local field, `R` and `R'` are
unique, because a rational continuation on a right half-plane is then unique
(`HasRationalContinuation.unique`, which assumes `1 < q`). For `q = 1` the spectral point is
`1` for every `s`, and the distinct rational functions `0` and `X − 1` both continue the zero
function.

## Relation with Theorem 3.3 of Godement–Jacquet

Let `F` be a nonarchimedean local field of characteristic `0` with residue cardinality `q` and
normalized absolute value `|·|`, `B` a central simple `F`-algebra of degree `n`, so that
`B ≅ M_m(D)` for a central division algebra `D` of degree `d` with `n = m d`, `ψ` a nontrivial
additive character and `π` an admissible irreducible representation of `Bˣ`. Godement–Jacquet
(printed pp. 29–30) write `Z(Φ, s, f) = ∫ Φ(x) f(x) |ν(x)|^s d^×x` for a multiplicative Haar
measure `d^×x`; taking `d^×x = dx / |ν(x)|^n`, `Z(Φ, s + (n − 1)/2, f)` is the integral in
item 1. For a coefficient `f` of `π`, `f̌(g) = f(g⁻¹)` is a coefficient of the contragredient
`π̌`. Theorem 3.3 (printed pp. 30–31) asserts:

* (1) there is one bound `s₀` such that the integrals `Z(Φ, s, f)` and `Z(Φ, s, f̌)` converge
  absolutely for `Re s > s₀`, for every `Φ` and every coefficient `f`;
* (2) `Z(Φ, s + (n − 1)/2, f) = Ξ(Φ, s, f) L(s, π)` and
  `Z(Φ, s + (n − 1)/2, f̌) = Ξ(Φ, s, f̌) L(s, π̌)` with fixed Euler factors `L(s, π)`,
  `L(s, π̌)`, independent of `Φ` and `f`, and functions `Ξ` that are polynomials in `q^(-s)` and
  `q^s`; in particular these integrals are rational functions of `q^(-s)`;
* (3) a finite sum of the `Ξ(Φᵢ, s, fᵢ)` is a nonzero constant;
* (4) `Ξ(Φ̂, 1 − s, f̌) = (−1)^{m(d−1)} ε(s, π, ψ) Ξ(Φ, s, f)` with `ε(s, π, ψ)` a constant
  times a power of `q^(-s)`, for the self-dual Haar measure. Multiplying by `L(1 − s, π̌)` gives
  `Z(Φ̂, 1 − s + (n − 1)/2, f̌) = γ(s) Z(Φ, s + (n − 1)/2, f)` with
  `γ(s) = (−1)^{m(d−1)} ε(s, π, ψ) L(1 − s, π̌) / L(s, π)`, a nonzero rational function of
  `q^(-s)` independent of `Φ` and `f`. The sign `(−1)^{m(d−1)}` is `−1` already for a
  quaternion division algebra (`m = 1`, `d = 2`); it is part of `γ`.

In this setting `B` carries its module topology over the local field `F`; then the set of
non-units of `B` (the zero set of the reduced norm) is closed and has measure zero for an
additive Haar measure, so extending a coefficient by zero does not change the integral over
`Bˣ` that Godement–Jacquet write.

Since `Φ ↦ Φ̂` is a bijection of the Schwartz–Bruhat space, item 1 for all `Φ` and every
individual coefficient `f` follows from the part of (1) and (2) for `f`, item 2 from the part
for `f̌`, and item 3 is the functional equation of (4) multiplied by `L(1 − s, π̌)`. The three
items pass from individual coefficients to their finite linear combinations, that is to all of
`simpleCoefficients π`, because the zeta integrals are linear in `f`: a finite sum of absolutely
convergent integrals converges absolutely on the intersection of the half-planes, the sum of
the rational continuations continues the sum, and the functional equation with the fixed factor
`γ` is preserved under sums (it holds for the sums off finitely many values of `q^(-s)`, and an
identity between rational functions that holds there holds wherever both sides are defined). So `HasSimpleZetaData` holds for `π` when the assertions (1), (2)
and (4) of Theorem 3.3 hold for `π`. It records only these
consequences: each pair `(Φ, f)` gets its own half-plane of convergence and its own rational
continuations, and assertion (3), the Euler factors and the value of `ε(s, π, ψ)` are not
recorded. `HasSimpleZetaData` is defined for every representation.

Theorem 3.4 of Godement–Jacquet (printed p. 36) is the model for passing such data through
parabolic induction. Its hypotheses are that the two inducing representations of the diagonal
blocks are admissible, that the centres act by scalars, and that the full assertions of
Theorem 3.3 hold for them and for their contragredients; its conclusion is that these
assertions hold for the induced representation. A transfer of the weaker `HasSimpleZetaData`
needs its own proof.

The measure is existential. Replacing `meas` by `c · meas` multiplies `Z(Φ, s, f)` by `c` and
`Z(Φ̂, s, f̌)` by `c²`, so the gamma factor is multiplied by `c`; with the self-dual measure the
gamma factor is the `γ` displayed in (4), sign included.

`HasSimpleZetaData` is stronger than
`IsSimpleGammaFactor q absF n ψ meas (simpleCoefficients π) gam` (module
`Langlands.Automorphic.DivisionMemberGammaFactor`) for its measure and gamma factor, when
`1 < q`. `IsSimpleGammaFactor` only requires the functional equation for those `Φ` and `f`
whose two zeta integrals already have rational continuations `R` and `R'`; by the uniqueness
of continuations for `1 < q`, these are the `R` and `R'` of `HasSimpleZetaData`, which also
asserts that the convergence and the continuations exist. The convergence and the
continuations are what the inductive argument of Godement–Jacquet §3 (Theorem 3.4) passes from
the inducing representations to the induced one, which is why the stronger predicate is the
one used there.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). §3, printed p. 29: the setting, the reduced trace, the Fourier transform (3.1) and
  the coefficients. Printed pp. 29–30: the zeta integral (3.2) and the measure `d^×x`.
  Theorem 3.3, printed pp. 30–31 (PDF pp. 40–41), assertions (1)–(4), with the sign
  `(−1)^{m(d−1)}` in (4) on printed p. 31. Theorem 3.4, printed p. 36 (PDF p. 46).
