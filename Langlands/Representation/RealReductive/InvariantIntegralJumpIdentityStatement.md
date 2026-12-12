# The jump identity of the invariant integral at a noncompact imaginary root

Module `Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`InvariantIntegralJumpIdentityStatement`, and proves nothing.

The proposition is the analytic part of Harish-Chandra's jump relation
`InvariantIntegralJumpRelationStatement` (module
`Langlands.Representation.RealReductive.InvariantIntegralJumpRelationStatement`): the formula
for the difference of the two one-sided limits of a derivative of the invariant integral across
the wall of a noncompact imaginary root. The data that the jump relation asserts to exist or to
have certain properties (the Cayley transform `𝔥'` and its θ-stability, the point `x'` in
`H̃''`, the one-sided limits) are hypotheses here.

## Setting

The notation is that of the page of `InvariantIntegralJumpRelationStatement`, section
*Setting*: `R : RealReductiveGroup 𝔸 G` with connected real points, the θ-stable Cartan
subalgebra `𝔥`, its Cartan subgroup `H = R.cartanSubgroup 𝔥 ≤ ⁰G`, a positive system `P`, the
ρ-cover `H̃ = R.rhoCover 𝔥 P`, the invariant integral `F_f^H = R.invariantIntegral 𝔥 P ν f`,
and the calculus on the ρ-cover of the module
`Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`: the points
`x exp~(Y)` (`rhoCoverCurve`), the derivatives `∂(Y)` (`rhoCoverDerivative`) and `∂(u)` for a
word `u` (`rhoCoverIteratedDerivative`), the regular set `H̃_{reg}` (`rhoCoverRegularSet`) and
the set `H̃''` (`rhoCoverImaginaryRegularSet`) where no imaginary root of the positive system is
singular. A value of `∂(u) F_f^H` at a point of `H̃` is read through `rhoCoverExtend`, as in the
jump relation.

## Hypotheses

1. `R.IsConnectedRealPoints`; `𝔥` is a θ-stable Cartan subalgebra; `α` is a noncompact
   imaginary root of `𝔥` (`R.IsNoncompactImaginaryCartanRoot 𝔥 α`).
2. `(T, U, V)` is a normalized root plane of `α`: `T ∈ 𝔥 ∩ ⁰𝔤` with `Im α(T) = 1`,
   `R.IsNoncompactCartanRootPlane α U V` and `[U, V] = T`.
3. `𝔥'` is a Lie subalgebra whose elements are the vectors `Z + bV` with `Z ∈ 𝔥`, `α(Z) = 0`
   and `b ∈ ℝ`; `V' ∈ 𝔥' ∩ ⁰𝔤` is the vector `V`; `κ : 𝔥 ∩ ⁰𝔤 → 𝔥' ∩ ⁰𝔤` is a real linear
   map with `κ(Y) = Y − Im α(Y) T`; and `𝔥'` is a θ-stable Cartan subalgebra.
4. `P` is a positive system of `𝔥` and `x = (s, z) ∈ H̃` satisfies `ξ_α(s) = 1` and
   `ξ_β(s) ≠ 1` for every `β ∈ P` other than `±α`.
5. `P'` is a positive system of `𝔥'` and `x' = (s', z')` is a point of its ρ-cover with
   `s' = s` as elements of `⁰G` and `x' ∈ H̃''`.
6. `d` are Iwasawa coordinates, `μ` is a Haar measure of `⁰G`, `μH` and `μH'` are
   right-invariant Haar measures of `H` and `H' = R.cartanSubgroup 𝔥'`, and `ν` on `H\⁰G` and
   `ν'` on `H'\⁰G` are compatible with them (`IsCompatible`).

## Statement

Under these hypotheses `InvariantIntegralJumpIdentityStatement` asserts a complex number
`c ≠ 0` such that for every `f` in the Schwartz space `𝒞(⁰G) = R.schwartzSpace d`, every
function `E'` on the ρ-cover of `P'` that is smooth on `H̃''` (`IsRhoCoverSmoothOn`) and equals
`F_f^{H'} = R.invariantIntegral 𝔥' P' ν' f` on the regular points, every word
`u = [Y₁, …, Y_k]` in `𝔥 ∩ ⁰𝔤` and all complex numbers `L₁`, `L₂`: if `∂(u) F_f^H(x exp~(tT))`
tends to `L₁` as `t → 0⁺` and to `L₂` as `t → 0⁻`, then

`L₁ − L₂ = c · ∏_j (∂(κ(Y_j)) + i Im α(Y_j) ∂(V')) E'(x')`.

The operator on the right is the image `∂(c_α u)` of `∂(u)` under the Cayley transform
`c_α = exp((π/2) ad(iU))`, as explained in the section *Normalized root planes and the Cayley
transform* of the page of `InvariantIntegralJumpRelationStatement`; in Lean it is the
`List.foldr` of `F ↦ ∂(κ(Y)) F + (i Im α(Y)) ∂(V') F` over the word, applied to `E'`. The
constant `c` is chosen after the data of hypotheses 1–6, so it may depend on the measures, on
`x`, `x'`, `P` and `P'`, and it does not depend on `f`, `E'` or `u`.

Since limits in `ℂ` are unique, whenever the one-sided limits exist the formula is the jump
formula of `InvariantIntegralJumpRelationStatement` for the same data. The module
`Langlands.Representation.RealReductive.InvariantIntegralJumpRelationReductionStatement` states
that `InvariantIntegralRegularityStatement` and this proposition together imply
`InvariantIntegralJumpRelationStatement`.

## Relation to the sources

Bouaziz 1994, §3.2, printed pp. 579–580, lists condition I3 among the properties of the
functions `ψ_H` attached to a compactly supported test function, for every jump datum
`(s, H, Ψ, H', Ψ', c_α)`:

`lim_{t→0⁺} ∂(τ_Ψ u)(b_Ψ ψ_H)(s exp(t i H_α)) − lim_{t→0⁻} (…) = i d(s) ∂(τ_{Ψ'}(c_α · u))(b_{Ψ'} ψ_{H'})(s)`,

with `d(s) ∈ {1, 2}`, and he refers to Varadarajan's book (LNM 576, cited as `[V], II-12`) for
the fact that the orbital integrals of a compactly supported smooth function satisfy these conditions.
The page of `InvariantIntegralJumpRelationStatement`, section *Relation to the sources*, shows
that in the normalization of `F_f^H` used by Knapp 1986, §XI.4, printed p. 402, and by the
Library, I3 becomes the formula above with some `c ≠ 0`: the shifts `τ_Ψ` disappear when `ψ_H`
is multiplied by `ξ_{ρ_Ψ} b_Ψ`; near `s` the functions `F_f^H` and `F_f^{H'}` agree, up to
constants fixed by the measures and locally constant signs, with `ξ_{ρ_Ψ} b_Ψ ψ_H` and
`ξ_{ρ_{Ψ'}} b_{Ψ'} ψ_{H'}`; and the choices of `P`, `P'`, `x'` and of the Cayley transform
change the right side by a sign independent of `u`. The semiregularity hypothesis 4 says that
the roots of `𝔥` vanishing at `s` are `±α`, as in Bouaziz's jump data; hypothesis 5 places
`x'` over `s`, where no imaginary root of `𝔥'` is singular, so that `E'` is smooth at `x'`
and the right side is defined, as Bouaziz remarks after I3.

For Schwartz functions the identity follows from the compactly supported case by continuity.
Harish-Chandra 1966, Theorem 2, printed p. 20 (proof in §13, printed pp. 26–27), shows that
the compactly supported smooth functions are dense in `𝒞(⁰G)`. Both sides of the identity are
continuous on `𝒞(⁰G)`: by the bounds of clause (a) of `InvariantIntegralRegularityStatement`
the derivatives of `F_f^H` near `x` on either side of the wall, and of `F_f^{H'}` near `x'`, are
bounded by finitely many Schwartz seminorms of `f`, uniformly in the point. So the one-sided
limits and the value at `x'` depend continuously on `f`, and the identity passes to the limit.

Knapp 1986, §XI.3, (11.34)–(11.36), printed p. 398, gives the case `G = SL(2, ℝ)`, and §XI.4,
item (3), printed pp. 402–403, states that these formulas embed in every pair of θ-stable Cartan
subalgebras joined by a Cayley transform along a noncompact imaginary root.

## Sources

- A. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. École Norm.
  Sup. (4) 27 (1994), 573–609: §3.2, the function `b_Ψ`, the jump data
  `(s, H, Ψ, H', Ψ', c_α)`, condition I3 and the reference to Varadarajan, printed
  pp. 579–580.
- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111: Theorem 2 (density of compactly supported smooth
  functions in the Schwartz space), printed p. 20, proved in §13, printed pp. 26–27.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §XI.3, (11.34)–(11.36), printed p. 398, and §XI.4, the
  functions `F_f^{G/T}` and item (3), printed pp. 402–403.
- V. S. Varadarajan, *Harmonic Analysis on Real Reductive Groups*, Lecture Notes in Math. 576,
  Springer, 1977, cited by Bouaziz as `[V], II-12`.
