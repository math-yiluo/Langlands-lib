# Smooth extension of the invariant integral when the more split orbital integrals vanish

Module `Langlands.Representation.RealReductive.InvariantIntegralExtensionStatement`,
namespace `Langlands.RealReductive`. It imports
`Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement` and uses its
calculus on the ρ-cover `H̃ = R.rhoCover 𝔥 P` (smoothness `IsRhoCoverSmoothOn`, the
seminorms `rhoCoverSchwartzSeminorm`, the Lie algebra `cartanZeroLieAlgebra 𝔥 = 𝔥 ∩ ⁰𝔤` of
`H`, the regular set `rhoCoverRegularSet`), the invariant integral `R.invariantIntegral` of
`Langlands.Representation.RealReductive.InvariantIntegral`, the Schwartz space
`R.schwartzSpace d` of `Langlands.Representation.RealReductive.Schwartz`, the split rank
`R.splitRank` and θ-stable Cartan subalgebras of `Langlands.Representation.RealReductive.Cartan`,
the Weyl discriminant `R.weylDiscriminant` of `Langlands.Representation.RealReductive.Regular`,
`cartanOrbitalIntegral` of `Langlands.Representation.RealReductive.WeylIntegrationStatement`
and the compatible quotient measures `IsCompatible` of `Langlands.QuotientIntegration`.

The proposition `InvariantIntegralExtensionStatement` is the item S14.4 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP14), the form of
Harish-Chandra's jump relations that the item S14.9 of the note uses. The module states it
and does not prove it.

## The statement

`InvariantIntegralExtensionStatement` says: let `R` have connected real points, `𝔥` be a
θ-stable Cartan subalgebra with Cartan subgroup `H = R.cartanSubgroup 𝔥`, `P` a positive
system, `d` Iwasawa coordinates, `μ` and `μH` Haar measures on `⁰G` and `H`, `ν` a measure on
`H\⁰G` compatible with them, and `f ∈ 𝒞(⁰G)`. Suppose that for every θ-stable Cartan
subalgebra `𝔥'` with `R.splitRank 𝔥 < R.splitRank 𝔥'`, every Haar measure `μH'` on
`H' = R.cartanSubgroup 𝔥'` and every `ν'` on `H'\⁰G` compatible with `μ` and `μH'`,
`cartanOrbitalIntegral 𝔥' ν' h f = 0` (that is `∫ f(x⁻¹ h x) dν'(H' x) = 0`) for every
`h ∈ H'` with `D(h) ≠ 0`. Then there is `E : H̃ → ℂ` such that

1. `E` is smooth on all of `H̃` (`IsRhoCoverSmoothOn 𝔥 P Set.univ E`);
2. `E` agrees with `F_f = R.invariantIntegral 𝔥 P ν f` at the regular points;
3. `sup_{H̃} (1 + σ)^r |∂(u) E| < ∞` for every word `u` in `𝔥 ∩ ⁰𝔤` and every `r ≥ 0`, so `E`
   lies in the Schwartz space of `H̃`;
4. if `f` has compact support, so has `E`.

### Reading of the encoding

- The regular points are dense in `H̃` (page of
  `Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`), so `E` is
  the unique continuous extension of `F_f` from the regular set, the design note's
  "`F_f^H` extends from the regular set". It may differ from the Lean function `F_f` at
  singular points, where `F_f` is `0` by definition.
- The hypothesis runs over the θ-stable Cartan subalgebras of larger split rank. Every
  Cartan subgroup is conjugate to a θ-stable one (item S14.1 of the design note), and
  orbital integrals are invariant under conjugation, so this is the note's "every Cartan
  subgroup of split rank greater than `k`".
- The hypothesis is asked for every Haar measure on `H'` and every compatible `ν'`. A Haar
  measure is unique up to a positive factor, and so is a compatible `ν'` given `μ` and `μH'`:
  it is a regular measure fixed on `C_c(H'\⁰G)` by Weil's formula, every element of which is
  an average of an element of `C_c(⁰G)`. So the hypothesis is the vanishing for one choice.
- Regular points of `H'` are written `R.weylDiscriminant h ≠ 0`, as in the Weyl integration
  formula (module `Langlands.Representation.RealReductive.WeylIntegrationStatement`).
- The conclusion does not state continuity in `f` of `f ↦ E`; the design note does not ask
  for it.

## Sources and comparison

- Knapp, *Representation Theory of Semisimple Groups* (1986). Knapp assumes that half the
  sum of the positive roots is analytically integral and works with `f ∈ C_c^∞(G)`.
  Printed page = PDF page − 14 (a scanned book). The relevant results, in order:
  - (11.36), printed p. 398: for `SL(2, ℝ)` with compact Cartan subgroup `B` and diagonal
    Cartan subgroup `T`, the jumps of `F_f^B` at the two singular points `θ = 0, π` of `B`
    are `πi` times values of `F_f^T`.
  - §XI.4, item (3), printed pp. 402–403: the announcement that these formulas embed in
    `G`: for θ-stable `𝔱₁ = 𝔱^⊥ ⊕ 𝔟_SL` and `𝔱₂ = 𝔱^⊥ ⊕ 𝔞_SL`, with `𝔟_SL ⊆ 𝔨`,
    `𝔞_SL ⊆ 𝔭` in a common `sl(2, ℝ)`, the jumps of `F_f^{T₁}` at generic points of
    `exp 𝔱^⊥` are given by the limiting values of `F_f^{T₂}` on `exp 𝔱^⊥`.
  - §XI.6, printed pp. 407–410, Propositions 11.7 and 11.8: smoothness of `F_f` on the
    regular set and off the noncompact imaginary walls.
  - Proposition 11.12, printed p. 418: for a semiregular `h₀` in a Cartan subgroup `B` and
    the more noncompact Cartan subgroup `A` obtained by the Cayley transform `c_β`, which
    contains `h₀`, there is `c ≠ 0` with `DF_f^B(h₀)⁺ − DF_f^B(h₀)⁻ = c c_β(D) F_f^A(h₀)`
    for all `D ∈ U(𝔟^ℂ)`. Here `c_β` carries `U(𝔟^ℂ)` onto `U(𝔞^ℂ)`, and the two sides
    are compared at the common point `h₀`. Knapp notes there that `h₀` centralizes the
    `sl(2, ℂ)` built from `β`, hence lies in `A`, and that `ξ_{c_β(α)}(h₀) = ξ_α(h₀)`.
  - Corollary 11.14, printed p. 419: for `h₀` in a Cartan subgroup `T` and `D ∈ U(𝔱^ℂ)`
    with `s_β D = −D` for every noncompact imaginary root `β` with `ξ_β(h₀) = 1`, the
    function `DF_f^T` extends continuously to a neighbourhood of `h₀`. This includes
    points on several walls, but only for these `D`. The sketch of its proof joins the
    components of the regular set near `h₀` by curves through regular and semiregular
    elements.
  - §XI.7, printed pp. 421–422, Theorem 11.18: Hirai's patching conditions (11.59) for the
    numerators of an invariant eigendistribution on two Cartan subgroups related by a
    Cayley transform. These conditions concern characters, not `F_f`.
- Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. ENS 27 (1994):
  condition I3, printed p. 580 (the jump relations for a jump datum `(s, H, Ψ, H', Ψ', c_α)`,
  `H'` the Cayley transform of `H` along a noncompact imaginary root `α`); §3.3, printed
  p. 581: `Car_j(G)` and `I_j(U)`, the invariant orbital integral functions vanishing on the
  Cartan subgroups `H` with `dim H_p > j`, and the statement that for `H ∈ Car_j(G)` and
  `ψ ∈ I_j(U)` the function `b_Ψ ψ_H` is smooth with compact support on `U ∩ H`;
  Théorème 3.3.1, printed p. 582 (surjectivity of `Π_j` onto these functions). This is the
  item for compactly supported `f`, in Bouaziz's normalization (`|D|^{1/2}` times a factor
  for the imaginary roots; on the comparison with the normalization here see the page of
  `InvariantIntegralRegularityStatement`). Bouaziz grades by `dim H_p`, the dimension of the
  vector part of `H`, which is the split rank plus the fixed dimension of the split part of
  the centre, so the order is the same. Printed page = PDF page + 571.
- Shelstad, *Characters and inner forms of a quasi-split group over R*, Compositio Math. 39
  (1979), proof of Lemma 5.3, printed p. 40: for `f` in the Schwartz space whose stable
  orbital integrals vanish on every Cartan subgroup strictly greater than `T` in her order,
  the stable invariant integral extends to a Schwartz function on `T`; this is the step in
  the stable form. Printed page = PDF page + 9.

### Scope

The design note states S14.4 for connected real points; the Lean statement has this
hypothesis, θ-stable `𝔥`, a positive system and a compatible quotient measure. The
hypothesis concerns orbital integrals only, not the weighted functions `F_f^{H'}`; at regular
points these differ by the nonzero factor `ε_R Δ`.

## Notes for a proof

- **Route of the design note.** By S14.3 (a) and (c) (module
  `Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`), `F_f`
  extends smoothly to `H̃_{In-reg}`, so the only obstructions are on the walls
  `ξ_β(h) = 1` of the noncompact imaginary roots `β`. Harish-Chandra's jump relations are
  stated at the semiregular points `s` of such a wall, the `s` with `ξ_β(s) = 1` at which
  `±β` are the only roots `α` with `ξ_α(s) = 1`. In the next three items `f` has compact
  support: Bouaziz states I3 for the space `I(U)`, which contains `J_G(φ)` for
  `φ ∈ C_c^∞(U)` (p. 580, citing Varadarajan, Part II).
- **The jump datum at `s` (Bouaziz, p. 580).** The derived algebra of `𝔤_s` is the real form
  `sl(2, ℝ)` of the `sl(2, ℂ)` built from `±β`, and `H` is a fundamental Cartan subgroup
  of `G_s`. Choose root vectors `X_{±β}` as Bouaziz does and put
  `𝔥_β = ker β ⊕ ℝ i(X_β − X_{−β})`. This is a Cartan subalgebra of `𝔤`, and its Cartan
  subgroup `H_β` (Bouaziz's `H'`) has split rank `k + 1`. As `s` centralizes `𝔤_s`, it
  lies in `H ∩ H_β`. The Cayley transform `c_β` is an element of the adjoint group of `𝔤_ℂ`
  relating `𝔥_ℂ` and `𝔥_{β,ℂ}`. It is used only on the complexified Cartan subalgebras,
  their roots and their symmetric algebras; it does not map real points of `H` near `s` to
  real points of `H_β`. It carries the imaginary roots of `𝔥` orthogonal to `β`
  bijectively onto the imaginary roots of `𝔥_β`, and `β` to a real root of `𝔥_β`. Write
  `β^∨` for the coroot of `β` (Bouaziz's `H_α`). Choose a positive system `Ψ` of the
  imaginary roots of `𝔥` adapted to `β`, that is, containing every imaginary root `γ` with
  `γ(β^∨) > 0`. Let `Ψ'` be the image under `c_β` of the roots in `Ψ` orthogonal to `β`.
  This `Ψ'` is a positive system of the imaginary roots of `𝔥_β`, and the transformed `β`
  is real and not in `Ψ'`. With `ψ = J_G(f)`, so that `ψ_H` is `|D|^{1/2}` times the orbital
  integral on `H_reg` and likewise on `H_β`, condition I3 says that for every
  `u ∈ S(𝔥_ℂ)` the difference of the one-sided limits as `t → 0±` of
  `∂(τ_Ψ(u))(b_Ψ ψ_H)(s exp(itβ^∨))` equals `i d(s) ∂(τ_{Ψ'}(c_β·u))(b_{Ψ'} ψ_{H_β})(s)`.
  Here `τ_Ψ` is the automorphism `X ↦ X + ρ_Ψ(X)` of `S(𝔥_ℂ)`, and `d(s)` is `2` or `1`
  according as the reflection in `β` is realized in `G_s` or not. Both sides are taken at
  the common point `s`. The left side is a pair of one-sided limits along a curve in `H`
  (they exist by I1 and Varadarajan's lemma "1-3-21", p. 579). The right side is the value
  at `s` of the smooth extension of `b_{Ψ'} ψ_{H_β}` (I2), defined because every imaginary
  root of `𝔥_β` differs from `1` at `s` (Bouaziz's remark after I3; Knapp, p. 418, where
  `ξ_{c_β(α)}(h₀) = ξ_α(h₀)` at the common point). Knapp's Proposition 11.12 is the
  analogous relation in his normalization, with an unspecified constant `c ≠ 0`, for
  `D ∈ U(𝔟^ℂ)` and `c_β(D)` on the other side.
- **Comparison with D14.2.** Let `P` be a positive system of all roots of `𝔥` whose
  nonimaginary roots are closed under complex conjugation relative to `𝔤` and whose
  imaginary roots are `Ψ`. The page of `InvariantIntegralRegularityStatement` (*Reading of
  the encoding*, on its item 7) shows that, with corresponding quotient measures,
  `F_f^P(h, z) = (z/|z|) b_Ψ(h) ψ_H(h)` at the regular points. The projection `H̃ → H` is
  a covering map. On a neighbourhood of `s` choose a local section `h ↦ (h, z(h))`. There
  `F_f^P` composed with the section is `φ · b_Ψ ψ_H`, with `φ = z/|z|` smooth and nowhere
  zero. So `F_f^P` extends smoothly across the wall near a point over `s` if and only if
  `b_Ψ ψ_H` does near `s`, and the jumps of the derivatives of the one vanish if and only if
  those of the other do. Another positive system differs from `P` by the transfer of item 7
  of S14.3 (second equation): a locally constant factor of modulus one, composed with a
  diffeomorphism of the ρ-covers over `H` (*Notes for a proof* on that page). So the
  conclusion holds for every positive system. On `H_β` no comparison is needed. The
  hypothesis applies to `H_β` (see *Reading of the encoding*), so `ψ_{H_β} = 0` on the dense
  set `H_{β,reg}`. Hence the smooth extension of `b_{Ψ'} ψ_{H_β}` near `s` is `0`, and the
  right side of I3 vanishes for every `u`.
- **Semiregular points.** As `τ_Ψ` is an automorphism of `S(𝔥_ℂ)`, every invariant
  derivative of `b_Ψ ψ_H` has equal one-sided limits at each semiregular point of the wall
  near `s` (all wall points near `s` are semiregular). Near `s` the points off the wall lie
  in `H_{In-reg}`, so `b_Ψ ψ_H` is smooth on both sides. Each of its derivatives extends continuously to the closure of each side (I1 with
  Varadarajan's lemma, and the factor of `b_Ψ` for `β` is a phase that is smooth up to the
  wall from each side). A function that is smooth up to a hypersurface from both sides,
  with matching derivatives of all orders on it, is smooth. So `F_f` extends smoothly
  across each noncompact imaginary wall at its semiregular points.
- **Points on several walls.** The remaining wall points, those with `ξ_α(h) = 1` for a
  second root `α ≠ ±β`, form a closed set contained in finitely many submanifolds of
  codimension at least 2 (the roots are not proportional, so the two conditions are
  independent). Off this set every derivative of the extension is a limit of derivatives on
  the dense set `H̃''`, hence bounded near it by S14.3 (a). So it extends continuously to
  the closure of each component of the regular set (the argument of Bouaziz's remark after
  I1, p. 579). An argument along curves through regular and semiregular points then gives
  smoothness there. Knapp uses this device in the sketch of the proof of Corollary 11.14,
  p. 419, which gives continuity at such points for the derivatives `D` with `s_β D = −D`.
  This step is a sketch, not taken from the cited sources.
- **Schwartz bounds.** The seminorms over `H̃` of the smooth extension equal those over the
  dense open `H̃''`, which are finite by S14.3 (a).
- **Compact support.** `E = F_f` on the dense regular set, and `F_f` has compact support by
  S14.3 (b); by continuity `E` vanishes on the open complement of `supp F_f`.
- **Warnings.** The jump relations do not identify neighbourhoods in `H̃` with
  neighbourhoods in the ρ-cover of `H_β`. Over the reals the Cayley transform does not even
  map `𝔥` to `𝔥_β`: in Knapp's `SL(2, ℝ)` example (§XI.7, Example 2, p. 422)
  `c_β(h_B) = h_A`, so the compact tangent direction `i h_B` goes to `i h_A`, which is not
  on the split line `ℝ h_A`. The comparison is made at the common point `s`, with `c_β`
  acting on `S(𝔥_ℂ)` only, as above. The positive system adapted to `β` is the one on `H`.
  The constants `d(s)` of I3 depend on whether the reflection in `β` is realized in `G_s`.
  Bouaziz states the jump relations for `C_c^∞` functions, citing Varadarajan, Part II
  (p. 580), and Knapp states Proposition 11.12 for `f ∈ C_c^∞(G)`. For Schwartz `f` one
  uses the continuity of S14.3 (a) and the density of `C_c^∞(⁰G)` in `𝒞(⁰G)`, or
  Harish-Chandra's original treatment.
