# Absolute convergence of intertwining integrals on a finite central covering

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`,
`P = M U` and `Q = M' V` parabolic subgroups of a connected reductive group
`G`, `w` a rational point conjugating the Levi data
(`IsWeylConjugation p l q l' w c`), and `jU`, `jV` lifts of the adelic points of
the unipotent radicals. The intertwining operator of
`Langlands.Covering.CentralCoverEisensteinSeries` is

\[
M(w,\lambda)\varphi(g)=m_Q(\pi g)^{-w\lambda}
\int_{(V(F)\cap wU(\mathbb A)w^{-1})\backslash V(\mathbb A)}
\varphi_\lambda(\sigma(w)^{-1}\,\iota_V(v)\,g)\,dv ,
\]

with integrand `intertwiningIntegrand hK π σ iU (iV ≫ q) jV w φ λ g`, a function
on the coset space `(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)`, and `φ_λ` the twist of `φ` by the
power `λ` of the Iwasawa height.

This module proves an integrable majorant for the integrand on the covering,
by the absolute-convergence argument of Mœglin–Waldspurger, *Spectral
decomposition and Eisenstein series*, II.1.6 (i): there is a threshold `R`
such that the integrand is dominated by one integrable function, uniformly for
`g` in a compact set and `λ` in a compact set of parameters regular for `R`.
The other assertions of II.1.6 (i), dependence on the rational double coset
`M'(F) w M(F)` and membership in the `wπ` automorphic summand, are not part of
this module. The domination allows Fubini arguments
for the intertwining integral, for example its interchange with compact
averages in `Langlands.Covering.CentralCoverIntertwiningCompactAverage`.

## Result

- `exists_coverIntertwiningIntegrand_majorant`: let `φ` be left invariant
  under the covering parabolic subgroup `parabolicCoverSubgroup σ iU l jU` and
  of moderate growth for a matrix representation `ρ`. There is a threshold `R`
  such that for every compact `C ⊆ E`, every linear coordinate system
  `e : ℂⁿ ≃ X` on the parameter space and every compact `Λ ⊆ ℂⁿ` of parameters
  regular for `R`, some integrable function `b` on
  `(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)` (for the measure `intertwiningMeasure`) bounds
  the integrand: `|intertwiningIntegrand … φ (e s) g x| ≤ b(x)` for all `x`,
  `g ∈ C` and `s ∈ Λ`.

## Proof

The argument is that of `Langlands.Global.intertwiningAbsoluteConvergence_of_eisenstein`,
with the covering Eisenstein series in place of the linear one.

1. `coverEisensteinAbsoluteConvergence` of
   `Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence` gives the
   threshold `R`: for every compact set of points and every compact set of
   regular parameters the twisted Eisenstein terms `φ_λ(σ(γ) y)` have a summable
   majorant `β` over the rational cosets `P(F) \ G(F)`.
2. `V(𝔸) = V(F) Ω` for a compact `Ω`
   (`AdelicSubgroupPoints.exists_isCompact_rational_mul_mem_range` of
   `Langlands.Global.AdelicIntertwiningConvergenceReduction`, using that `V`
   is smooth, connected and unipotent). The majorant `β` is taken for the
   compact set `jV(Ω) C`.
3. To each `δ ∈ V(F)` attach the rational coset
   `intertwiningRationalCoset F p w δ = P(F) w⁻¹ δ`. Two elements with the same
   coset differ by an element of `V(F) ∩ wU(𝔸)w⁻¹`
   (`mul_inv_mem_intertwiningRationalSubgroup`). The lemma
   `LeftCosetSpace.exists_integrable_majorant_of_cover` of
   `Langlands.Global.LeftCosetImageMajorant` then turns the summable `β` into
   an integrable `b` on the coset space with `β(P(F) w⁻¹ δ) ≤ b(δ ω)` for all
   `δ ∈ V(F)` and `ω ∈ Ω`; it needs the measure of `Ω` to be finite and the
   intersection subgroup to be discrete.
4. For a class `x`, write its representative `v ∈ V(𝔸)` as `v = δ ω` with
   `δ ∈ V(F)` and `ω ∈ Ω`. Since `jV` agrees with `σ` on rational points
   (`hjV.rational`), `σ(w)⁻¹ jV(v) g = σ(w⁻¹ δ) · jV(ω) g`. So the integrand
   at `x` and `g` is a twisted Eisenstein term at the rational coset
   `P(F) w⁻¹ δ`, evaluated at the point `jV(ω) g` of `jV(Ω) C`; by left
   invariance of `φ` it depends only on the coset and not on the
   representative (`parameterTwist_eq_of_representative` of
   `Langlands.Covering.CentralCoverEisensteinRationalCosets`). It is therefore
   bounded by `β(P(F) w⁻¹ δ) ≤ b(x)`.
