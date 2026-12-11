# Harish-Chandra's invariant integral on a compact Cartan subgroup

`Langlands.RealReductive.CompactCartanInvariantIntegralStatement` is Harish-Chandra's
regularity theorem for the invariant integral on a compact Cartan subgroup, Wallach 1988,
Theorem 7.4.6, together with the smooth extension across the walls of the compact roots
(Bouaziz 1994, condition I2).

## Setting

`R : RealReductiveGroup 𝔸 G` has connected real points (`IsConnectedRealPoints`), and `𝔥` is an
elliptic Cartan subalgebra (`IsEllipticCartan`): a θ-stable Cartan subalgebra of split rank `0`,
so that `𝔥 ∩ 𝔭` is the split central part `𝔞_G` and the Cartan subgroup
`T = R.cartanSubgroup 𝔥` of `⁰G = R.zeroGroup` is compact. These are the compact θ-stable Cartan
subgroups of `⁰G`. Every root of `(𝔤_ℂ, 𝔥_ℂ)` vanishes on `𝔞_G` and so takes imaginary values on
`𝔥`. `P` is a positive system (`IsCartanPositiveSystem`), `d` a choice of Iwasawa coordinates
(which fixes the Schwartz seminorms), `μ` and `μH` Haar measures on `⁰G` and `T`, and `ν` a
measure on `T\⁰G` compatible with them (`IsCompatible`). For `f` in the Schwartz space
`𝒞(⁰G)` (`schwartzSpace d f`) the invariant integral is `F_f = R.invariantIntegral 𝔥 P ν f`,
a function on the ρ-cover `T̃ = R.rhoCover 𝔥 P` (the module
`Langlands.Representation.RealReductive.InvariantIntegral`).

## Conclusions

- (i) Some function `E` on `T̃` is smooth on the regular set `T̃'` (`rhoCoverRegularSet`: no
  root character `ξ_α`, `α ∈ P`, takes the value `1`) and agrees with `F_f` there. Smoothness is
  `IsRhoCoverSmoothOn`: smoothness along the lifted exponential curves
  `Y ↦ (t exp Y, z e^{ρ(Y)})`, `Y ∈ 𝔥 ∩ ⁰𝔤`.
- (ii) For every word `u` of derivatives along `𝔥 ∩ ⁰𝔤` and every weight `r ≥ 0` there are a
  constant `C` and finitely many Schwartz seminorms `schwartzDerivativeSeminorm d xᵢ yᵢ sᵢ`
  such that `sup_{T̃'} (1 + σ)^r |∂(u) E| ≤ C ∑ᵢ p_{xᵢ, yᵢ, sᵢ}(f)` for every `f ∈ 𝒞(⁰G)` and
  every `E` as in (i) (`rhoCoverSchwartzSeminorm`). As `T` is compact, `σ` is bounded on it and
  the weight changes only the constant; the bound with `r = 0` is the continuity of
  `f ↦ F_f` from `𝒞(⁰G)` to Wallach's space `B(T')` of smooth functions on `T'` all of whose
  derivatives are bounded.
- (iii) Some function `E` on `T̃` is smooth on the set `T̃_{In-reg}`
  (`rhoCoverNoncompactRegularSet`: no character `ξ_α` of a noncompact imaginary root `α ∈ P`
  takes the value `1`) and agrees with `F_f` on the regular set: `F_f` extends smoothly across
  the walls of the compact roots.

The three conclusions are written with the predicates and seminorms of the general statement
`InvariantIntegralRegularityStatement` (the module
`Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`). For an
elliptic `𝔥` every root is imaginary, so the set `H̃''` of that statement is the regular set
`T̃'` used here.

## Sources and how they give the statement

Wallach 1988, 7.4.5, printed p. 246, defines `F_f^T(t) = Δ(t) ∫_G f(g t g⁻¹) dg` on the regular
set `T'` of a compact Cartan subgroup `T`, for `ρ` integral on `T` (always attained on a finite
covering group). Theorem 7.4.6, printed p. 247, states: (1) for `f ∈ C_c^∞(G)` the function
`F_f^T` lies in `B(T')`; (2) the map `f ↦ F_f^T` extends to a continuous map from `𝒞(G)` to
`B(T')`. With the convergence of the orbital integrals at regular points, which is the Library
statement `RegularOrbitalWeightIntegrableStatement` applied to the bound of a Schwartz function
by `Ξ (1 + σ)^{−r}`, this extension is `F_f^T` itself; clauses (i) and (ii) are this theorem on
the ρ-cover, where `F_f(t, −z) = −F_f(t, z)` and `z² = ξ_{2ρ}(t)`, so that integrality of `ρ` is
not needed.

Bouaziz 1994, §3.2, printed p. 579, condition I2: for every positive system `Ψ` the function
`b_Ψ ψ_H` extends to a smooth function on `H_{In-reg}`; by printed p. 580 the orbital integrals
of compactly supported smooth functions satisfy it. Clause (iii) states this for `f ∈ 𝒞(⁰G)`.
It follows from the compactly supported case, the density of `C_c^∞(⁰G)` in `𝒞(⁰G)` (Wallach
1988, 7.1.1, Theorem (1), printed p. 227) and the bounds (ii): the derivatives of the extensions
are continuous on `T̃_{In-reg}`, so their suprema there are those over the dense subset `T̃'`.

This statement follows from its parametric form
`ParametricCompactCartanInvariantIntegralStatement` (the module
`Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralStatement`), the
same theorem for smooth families `a ↦ u_a` of Schwartz functions: it is the case of a constant
family `u_a = f`, with the same seminorm bounds in clause (ii). The implication is the statement
`CompactCartanInvariantIntegralOfParametricStatement`.

This module states the theorem and does not prove it.

Sources: Wallach, *Real Reductive Groups I* (1988), 7.1.1, printed p. 227, 7.4.5, printed
p. 246, and Theorem 7.4.6, printed p. 247 (source `wallach-1988-real-reductive-groups-i`,
SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`); Bouaziz,
*Intégrales orbitales sur les groupes de Lie réductifs* (1994), §3.2, condition I2, printed
pp. 579–580 (source `bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`).
