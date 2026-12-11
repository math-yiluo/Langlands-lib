# Harish-Chandra's jump relation at a noncompact imaginary root

Module `Langlands.Representation.RealReductive.InvariantIntegralJumpRelationStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`InvariantIntegralJumpRelationStatement`, and proves nothing.

## Setting

`R : RealReductiveGroup 𝔸 G` has connected real points (`R.IsConnectedRealPoints`). The
other data are:

- `𝔥`, a θ-stable Cartan subalgebra (`R.IsThetaStableCartan 𝔥`), with Cartan subgroup
  `H = R.cartanSubgroup 𝔥 ≤ ⁰G`, a positive system `P` (`R.IsCartanPositiveSystem 𝔥 P`), the
  ρ-cover `H̃ = R.rhoCover 𝔥 P` of pairs `(h, z)` with `z² = ξ_{2ρ}(h)`, and the invariant
  integral `F_f^H = R.invariantIntegral 𝔥 P ν f` (module
  `Langlands.Representation.RealReductive.InvariantIntegral`):
  `F_f^H(h, z) = ε_R(h) z ∏_{β∈P} (1 − ξ_β(h)⁻¹) ∫_{H\⁰G} f(g⁻¹ h g) dν`.
- `α`, a noncompact imaginary root of `𝔥` (`R.IsNoncompactImaginaryCartanRoot 𝔥 α`: `α` takes
  imaginary values on `𝔥` and its root space lies in `𝔭_ℂ`). `α` need not lie in `P`.
- Calculus on the ρ-cover, from the module
  `Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`: for `Y` in
  `𝔥 ∩ ⁰𝔤 = R.cartanZeroLieAlgebra 𝔥`, `x exp~(Y)` is the point `(h exp Y, z e^{ρ(Y)})`
  (`rhoCoverCurve`), `∂(Y)` is the derivative along `t ↦ x exp~(tY)` (`rhoCoverDerivative`),
  and a word `u = [Y₁, …, Y_k]` gives `∂(u) = ∂(Y₁) ⋯ ∂(Y_k)` (`rhoCoverIteratedDerivative`).
  `H̃_{reg}` is `rhoCoverRegularSet` and `H̃''` is `rhoCoverImaginaryRegularSet`, the points
  where no imaginary root `β ∈ P` has `ξ_β(h) = 1`.

## Normalized root planes and the Cayley transform

A *normalized root plane* of `α` is a vector `T ∈ 𝔥 ∩ ⁰𝔤` with `Im α(T) = 1` together with a
noncompact imaginary root plane `U, V` of `α` (`R.IsNoncompactCartanRootPlane α U V`, module
`Langlands.Representation.RealReductive.CompactCartanRootPlane`: `U, V ∈ 𝔭`, `U ≠ 0`,
`[Z, U] = −Im α(Z) V` and `[Z, V] = Im α(Z) U` for `Z ∈ 𝔥`) with `[U, V] = T`. The vectors
`U ∓ iV` span the root spaces of `±α`. The module `CompactCartanRootPlane` proves that a
normalized root plane exists when `𝔥` is a compact Cartan subalgebra
(`exists_normalizedNoncompactCartanRootPlane`); the statement asserts it for every θ-stable
`𝔥`.

The Cayley transform along `α` is `c_α = exp((π/2) ad(iU))`, an inner automorphism of `𝔤_ℂ`.
By `normalizedNoncompactCartanRootPlane_expAd` (module
`Langlands.Representation.RealReductive.NoncompactCartanRootCayley`) at `t = π/2`, it sends
`Y ∈ 𝔥` to `κ(Y) + i Im α(Y) V` with `κ(Y) = Y − Im α(Y) T ∈ ker α`. So it maps `𝔥_ℂ` onto
`𝔥'_ℂ` for `𝔥' = ker α ⊕ ℝ V`, the Cartan subalgebra of Bouaziz's jump data (there written
`Ker α ⊕ ℝ i(X_α − X_{−α})`), and on differential operators it sends the word
`[Y₁, …, Y_k]` to `∏_j (∂(κ(Y_j)) + i Im α(Y_j) ∂(V))`, an operator with complex coefficients
built from derivatives along vectors of `𝔥' ∩ ⁰𝔤`. In the Lean statement this operator is the
`List.foldr` of `F ↦ ∂(κ(Y)) F + (i Im α(Y)) ∂(V') F` over the word, applied to `E'`.

## Statement

`InvariantIntegralJumpRelationStatement` says: for every `R` with connected real points,
θ-stable Cartan subalgebra `𝔥` and noncompact imaginary root `α` of `𝔥`,

1. a normalized root plane `(T, U, V)` of `α` exists; and
2. for every normalized root plane `(T, U, V)` there are a Lie subalgebra `𝔥'`, an element
   `V'` of `𝔥' ∩ ⁰𝔤` and a real linear map `κ : 𝔥 ∩ ⁰𝔤 → 𝔥' ∩ ⁰𝔤` such that
   - `𝔥'` consists of the vectors `Z + bV` with `Z ∈ 𝔥`, `α(Z) = 0`, `b ∈ ℝ`; `V'` is `V`;
     `κ(Y) = Y − Im α(Y) T`;
   - `𝔥'` is a θ-stable Cartan subalgebra with `splitRank 𝔥' = splitRank 𝔥 + 1`;
   - for every positive system `P` of `𝔥` and every `x = (s, z) ∈ H̃` with `ξ_α(s) = 1` and
     `ξ_β(s) ≠ 1` for every `β ∈ P` other than `±α` (a semiregular point of the wall of `α`):
     `s` lies in `H' = R.cartanSubgroup 𝔥'`, and for every positive system `P'` of `𝔥'` and
     every point `x' = (s, z')` of its ρ-cover over the same `s`,
     - `x'` lies in `H̃''` (no imaginary root of `P'` is singular at `s`), and
     - for all Iwasawa coordinates `d`, a Haar measure `μ` of `⁰G`, Haar measures `μH` of `H`
       and `μH'` of `H'` and measures `ν` on `H\⁰G` and `ν'` on `H'\⁰G` compatible with them
       (`IsCompatible`), there is a complex `c ≠ 0` such that for every `f` in the Schwartz
       space `𝒞(⁰G) = R.schwartzSpace d`, every function `E'` on the ρ-cover of `P'` that is
       smooth on `H̃''` (`IsRhoCoverSmoothOn`) and equals `F_f^{H'}` on the regular
       points, and every word `u` in `𝔥 ∩ ⁰𝔤`, the limits
       `L₁ = lim_{t→0⁺} ∂(u) F_f^H(x exp~(tT))` and `L₂ = lim_{t→0⁻} ∂(u) F_f^H(x exp~(tT))`
       exist and

       `L₁ − L₂ = c · ∂(c_α u) E'(x')`.

The constant `c` depends on the measures, on `x`, `x'`, `P` and `P'`, and on nothing else; it
does not depend on `f` or on `u`. The points `x exp~(tT)` with `0 < |t|` small are regular,
because `ξ_α(s exp(tT)) = e^{it}` and the other root characters do not take the value `1` near
`s`; there `∂(u) F_f^H` is the derivative of the invariant integral itself. A smooth extension
`E'` exists by clause (a) of `InvariantIntegralRegularityStatement` for `𝔥'`; it is unique
near `x'`, since the regular points are dense, so the right-hand side depends only on `f`.

## Relation to the sources

Bouaziz 1994, §3.2, printed pp. 579–580, takes a semisimple `s` whose centralizer has derived
algebra `sl(2, ℝ)`, a fundamental Cartan subgroup `H` of `G_s` with roots `±α` in `𝔤_s`, and
the Cayley transform `H'`; the roots of `𝔥` that vanish at `s` are then `±α`, which is the
semiregularity hypothesis above. Condition I3 reads, for `u ∈ S(𝔥_ℂ)` and a positive system
`Ψ` of the imaginary roots adapted to `α`,

`lim_{t→0⁺} ∂(τ_Ψ u)(b_Ψ ψ_H)(s exp(t i H_α)) − lim_{t→0⁻} (…) = i d(s) ∂(τ_{Ψ'}(c_α · u))(b_{Ψ'} ψ_{H'})(s)`,

with `ψ_H = |D|^{1/2} ∫ f(g h g⁻¹) dġ`, `b_Ψ = ∏_{β∈Ψ} (1 − ξ_β(h⁻¹))/|1 − ξ_β(h⁻¹)|`,
`τ_Ψ(X) = X + ρ_Ψ(X)` and `d(s) ∈ {1, 2}`. It is stated for compactly supported test
functions. Both sides are continuous on `𝒞(⁰G)` by the Schwartz bounds of clause (a) of
`InvariantIntegralRegularityStatement` (for `H`, and for `H'` at `x'`, where no imaginary root
of `𝔥'` is singular), and compactly supported smooth functions are dense in `𝒞(⁰G)`, so the
relation extends to Schwartz functions. The statement here is the same relation in the
normalization of `F_f^H` used by Knapp 1986, §XI.4, printed p. 402, and by the Library:

- `∂(τ_Ψ u)(b_Ψ ψ_H) = ξ_{−ρ_Ψ} ∂(u)(ξ_{ρ_Ψ} b_Ψ ψ_H)`, so the shifts `τ_Ψ` disappear once
  `ψ_H` is multiplied by `ξ_{ρ_Ψ} b_Ψ`.
- Near `s`, `F_f^H = ±c₁ ξ_{ρ_Ψ} b_Ψ ψ_H`, with `Ψ` the imaginary roots in `P`, a local
  branch of `ξ_{ρ_Ψ}` and a constant `c₁ > 0` fixed by the measures:
  `|z ∏_{β∈P}(1 − ξ_β⁻¹)| = |D|^{1/2}`; the real roots contribute
  `ε_R ∏ (1 − ξ_β⁻¹)/|…| = 1` and a locally constant sign to the phase of `z`; the imaginary
  roots contribute `b_Ψ` and `ξ_{ρ_Ψ}` to the phase of `z`; and a pair `β, ±β̄` of complex
  roots in `P` (`ξ_β̄ = conj ξ_β`) contributes, together with its part of the phase of `z`,
  the constant `1` or `−1`. The same holds for `F_f^{H'}` on the regular points near `s`, on
  both sides of the wall of the real root `α' = c_α(α)`, which is singular at `s`.
- Changing `Ψ` changes `ξ_{ρ_Ψ} b_Ψ` only by a sign, so no adaptedness hypothesis is needed
  on `P`; changing `P'` or the point `x'` over `s` changes the right side by a sign.
- Bouaziz's Cayley transform `exp(−(iπ/4) ad(X_α + X_{−α}))` and `exp((π/2) ad(iU))` differ by
  conjugation by an element of `H` and, on `𝔥'`, at most by the reflection in `α'`, which is
  realized in `G_s`; this changes `∂(c_α u) E'(x')` by a sign independent of `u`.

So the jump relation holds with some `c ≠ 0`; the statement asserts the existence of `c`
rather than its value, which is `i d(s)` times a factor fixed by the measures, the values of
`ξ_{ρ_Ψ}` and `ξ_{ρ_{Ψ'}}` at `s` and the signs above.

Knapp 1986, §XI.3, (11.34)–(11.36), printed p. 398, gives the case `G = SL(2, ℝ)`: with
`B` compact and `T` split, `F_f^B(0⁺) − F_f^B(0⁻) = πi F_f^T(a₀)` and the first derivative of
`F_f^B` is continuous at `0`, in agreement with the right side `c · i ∂(V) F_f^T(a₀) = 0`
for the word `[T]`, since `F_f^T` is even. §XI.4, item (3), printed pp. 402–403, states that
these formulas embed in every pair of θ-stable Cartan subalgebras `𝔱^⊥ ⊕ 𝔟_{SL}` and
`𝔱^⊥ ⊕ 𝔞_{SL}` joined in this way.

## Sources

- A. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. École Norm.
  Sup. (4) 27 (1994), 573–609: §3.2, the function `b_Ψ`, the jump data
  `(s, H, Ψ, H', Ψ', c_α)` and condition I3, printed pp. 579–580.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §XI.3, (11.34)–(11.36), printed p. 398, and §XI.4, the
  functions `F_f^{G/T}` and item (3), printed pp. 402–403.
