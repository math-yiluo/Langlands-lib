# Intertwining operators of Weyl elements fixing a wall

Module `Langlands.Global.AdelicStandardIntertwiningWallShiftStatement` states
`Langlands.Global.StandardIntertwiningWallShiftStatement`. The file states the proposition and
does not prove it.

## The statement

Let `F` be a number field, `G` a connected reductive group over `F` with a maximal split torus
`i : T → G` and a generic cocharacter `ν`, and `D` relative root reflection data. Let `S` and
`S₂` be standard indices, `π₂` a retraction of the Levi subgroup of `P_{S₂}`, and `(ws, cs)` a
Weyl conjugation (`IsWeylConjugation`) from `P_S` to `P_{S₂}`; it presents an element
`s ∈ Ω(S, S₂)` acting on parameters by `realWeylParameter … cs π₂`. Let `α ∈ Δ_0 ∖ S` be a simple
root such that `s` fixes pointwise the hyperplane `⟨μ, α^∨⟩ = 0` of `𝔞_S^*`, both sides read in
`𝔞_0^*` through `restrictToTorus` (this is the hypothesis on `s` in clause 1 of
`WavePacketMainTermFamilyStatement`).

Then for every compact subgroup `K` of `G(𝔸)` with `P_S(𝔸)K = P_{S₂}(𝔸)K = G(𝔸)` (the two
`IsIwasawaCompact` hypotheses), every function `φ` on `G(𝔸)` that is left invariant under
`U_S(𝔸)M_S(F)`, all complex parameters `μ`, `δ ∈ 𝔞_{S,ℂ}^*` with `⟨δ, α^∨⟩ = 0`, and all
`g ∈ G(𝔸)`,

`M(s, μ + δ)φ(g) = M(s, μ)φ(g)`.

Here `M(s, ·)` is `IsIwasawaCompact.intertwiningOperator` for the representative `ws`, `cs` and
`π₂`: `M(s, μ)φ(g) = m_{S₂}(g)^{−sμ} ∫ φ_μ(ws⁻¹ v g) dv`, the integral over
`(U_{S₂}(F) ∩ ws U_S(𝔸) ws⁻¹) \ U_{S₂}(𝔸)` (taken as `0` when the integrand is not integrable),
where `φ_μ(x) = m_S(x)^μ φ(x)` and `m_S`, `m_{S₂}` are the height functions of `P_S`, `P_{S₂}`
for `K`. The identity holds for all parameters, with no regularity assumption on `μ`.

## Source and why it holds

J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit formulas*,
Amer. J. Math. 104 (1982), §1, p.1293 (`arthur-1982-eisenstein-distributions-II`), gives an
elementary formula (1.3) for Levi subgroups `M`, `M₁` contained in a Levi subgroup `L` and an
element `t` that fixes `𝔞_L` pointwise: for `k ∈ K`, the restriction of `M(t, λ)φ` to `L(𝔸)k`
equals the intertwining operator of `L` applied to the restriction of `φ`. So it is an equality
after restriction to the Levi subgroup `L`. In particular, Arthur notes, `M(t, λ)` "depends only on
the projection of `λ` onto `(𝔞_M^L)^*_ℂ`". The present statement is the case `L = M_{S ∪ {α}}`,
which has rank one relative to `M_S`: the space `𝔞_S^{S ∪ {α}}` is a line. Arthur uses the formula
in §2 to show that his functions `d_Q(Λ)` form a `(G, M)`-family. E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011),
§8, p.328 (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`), follows Arthur's §§1–2
there.

The Library's operator is an integral over a quotient of `U_{S₂}(𝔸)` in `G(𝔸)`, not an operator
of the Levi subgroup. So the argument for it computes heights in the containing standard parabolic
`R = P_{S ∪ {α}}` and does not restrict to `M_{S ∪ {α}}`.

1. The hyperplane `⟨μ, α^∨⟩ = 0` of `𝔞_S^*` is `𝔞_{S ∪ {α}}^*`, so `δ` is the restriction to
   `P_S` of a parameter `ν` of `R`. An element of `Ω(S, S₂)` that fixes this hyperplane pointwise
   lies in the Weyl group of `M_{S ∪ {α}}`. So `s` has a representative `w` in
   `M_{S ∪ {α}}(F) ⊆ R(F)`, and `S₂ ⊆ S ∪ {α}`. On left `U_S(𝔸)M_S(F)`-invariant functions, the
   operators for two representatives of `s` agree (as in
   `intertwiningRepresentativeIndependence`).
2. For this representative, the integration variable `v` lies in `U_{S₂}(𝔸) ⊆ R(𝔸)`. The extra
   factor of the integrand at `μ + δ` is `m_S(w⁻¹ v g)^δ = m_R(w⁻¹ v g)^ν`, and this equals
   `m_R(g)^ν`, because the height of `R` is trivial on the rational point `w⁻¹` and on the
   unipotent `v`. So the integral at `μ + δ` is `m_R(g)^ν` times the integral at `μ`.
3. The parameter map sends `μ + δ` to `sμ + ν|_{P_{S₂}}`, so the normalizing factor at `μ + δ` is
   `m_{S₂}(g)^{−sμ} m_R(g)^{−ν}`. Its factor `m_R(g)^{−ν}` cancels the factor `m_R(g)^ν` of
   step 2.

Steps 2 and 3 are the Library lemma `IsIwasawaCompact.intertwiningOperator_add_parameterRestrict`
(module `Langlands.Global.AdelicIntertwiningParameterShift`), for two parabolics in a closed
subgroup `R` and a representative that is a rational point of `R`. Its specialization
`StandardParabolicFamily.intertwiningOperator_add_of_rootFunctional_eq_zero` (module
`Langlands.Global.AdelicStandardWeylSteps`) covers standard parabolics, a representative in the
standard Levi points of `S ∪ {α}`, and `δ` in the kernel of the root form of `α`.
