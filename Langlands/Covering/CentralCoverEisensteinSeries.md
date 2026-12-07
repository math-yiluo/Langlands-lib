# Eisenstein series and intertwining operators on finite central coverings

The module `Langlands.Covering.CentralCoverEisensteinSeries` defines, for a covering
`π : E →* AdelicGroupPoints F G` with a lift `σ : rationalSubgroup F G →* E` of the rational
points (module `Langlands.Covering.CentralCoverAutomorphicForms`), the Eisenstein series and
the global intertwining operators of a parabolic subgroup as actual sums and integrals. The
definitions use the parabolic data, the Iwasawa height and the measures of the linear modules
`Langlands.Global.AdelicEisensteinSeries` and `Langlands.Global.AdelicIntertwiningOperator`.
All declarations are in the namespace `Langlands.Covering.CentralCover`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`: §2.1 (journal p.190), the
  height `m_P` and `W(P, Q)`; §2.2 (p.191), formula (2.1) for `E(φ, λ)` and the definition of
  `M(w, λ)`.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-eisenstein-definitions`
  (chapter file `06.1_pp_78_100_Definitions.pdf`): II.1.5 (printed pp.85–86), the Eisenstein
  series on a finite central covering as the sum over `P(k) \ G(k)` lifted to the covering,
  and II.1.6 (printed pp.87–88), the intertwining operators as integrals over
  `(V(k) ∩ wU(k)w⁻¹) \ V(𝔸)`.
- The same book, registered as `moeglin-waldspurger-1995-hypotheses-notation`: I.1.3 (1) and
  (3), printed pp.3–4, the lifts of `G(k)` and of `U(𝔸)` used in these formulas.

## Definitions

- `parameterTwist hK π φ λ e = φ(e) · m_P(π e)^λ`, with `hK.heightPower` of the linear
  module. The height is read through `π`, as in MW II.1.5.
- `eisensteinSeries hK π σ φ λ e = ∑' c : P(F) \ G(F), parameterTwist hK π φ λ (σ(γ_c) e)`,
  where `γ_c = Quotient.out c` is a chosen representative of the coset `c`
  (`ParabolicRationalCosets F p`). It is the unconditional sum (`tsum`), equal to `0` where the
  terms are not summable, exactly as `IsIwasawaCompact.eisensteinSeries`. When `φ` is left
  invariant under `σ(P(F))` the terms do not depend on the representatives.
- `parabolicCoverSubgroup σ iU l jU = jU(U(𝔸)) ⊔ σ(M(F))`, for a lift
  `jU : parabolicUnipotentImage F p iU →* E` of `U(𝔸)` and the rational Levi points
  `parabolicLeviRationalImage F p l` (as a subgroup of `G(F)`). The inducing functions of
  the Eisenstein series are the automorphic functions on `parabolicCoverSubgroup \ E`
  (MW I.2.17, II.1.5).
- `rationalInnerPoint F G w`: the point `innerAdelicPoint F G w` of a point `w` over the base,
  as an element of `rationalSubgroup F G` (by `innerAdelicPoint_eq_rational`).
- `adelicPoints_range_le_parabolicUnipotentImage F q iV` (theorem): the adelic points of the
  subgroup functor `range (iV ≫ q)` lie in `parabolicUnipotentImage F q iV`. It lets the lift
  of `V(𝔸)` be given on the same subgroup as the lift `jU` of `U(𝔸)`.
- `intertwiningIntegrand hK π σ iU j jV w φ λ e x = φ_λ(σ(w)⁻¹ jV(v_x) e)`, for the chosen
  representative `v_x ∈ V(𝔸)` of each class `x ∈ (V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)` and a homomorphism
  `jV` from the adelic points of `range j` to `E`.
- `intertwiningIntegral hK π σ iU j jV w φ λ e` is the Bochner integral of the integrand for
  `intertwiningMeasure F p iU j (innerAdelicPoint F G w)`, the quotient of the Haar measure of
  `V(𝔸)` normalized by `vol(V(F) \ V(𝔸)) = 1`. It is `0` where the integrand is not
  integrable, as for the linear integral.
- `intertwiningOperator hK hK' π σ iU l iV jV c π' w φ λ e =
  m_Q(π e)^{-wλ} · intertwiningIntegral … (iV ≫ q) … e`, with `wλ = weylParameter l c π' λ` and
  `jV : parabolicUnipotentImage F q iV →* E` restricted along
  `adelicPoints_range_le_parabolicUnipotentImage`. This is BL's `M(w, λ)φ`, normalized so that
  `[M(w, λ)φ]_{wλ}` is the integral, as in the linear `IsIwasawaCompact.intertwiningOperator`.

## Well-definedness on the quotients

The representatives are chosen by `Quotient.out`, as in the linear modules. If `φ` is left
invariant under `parabolicCoverSubgroup σ iU l jU`, and `jV` is a lift of `V(𝔸)` agreeing with
`σ` on `V(F)` (`IsUnipotentLift`), then the integrand does not depend on the representative:
for `δ ∈ V(F) ∩ wU(𝔸)w⁻¹`, `σ(w)⁻¹ jV(δ) = σ(w⁻¹δw) σ(w)⁻¹` and `w⁻¹δw ∈ U(F)`, on which `σ`
agrees with `jU`. The module does not prove this.

## Identity covering

For `π = MonoidHom.id`, `σ = (rationalSubgroup F G).subtype` and the subtype lifts the
definitions reduce to the linear ones. The module proves:

- `eisensteinSeries_id`: `eisensteinSeries` is `IsIwasawaCompact.eisensteinSeries` (by `rfl`);
- `intertwiningOperator_id`: `intertwiningOperator` is
  `IsIwasawaCompact.intertwiningOperator` (by `rfl`);
- `parabolicLeviRationalImage_le_rationalSubgroup`: `M(F) ≤ G(F)` inside `G(𝔸)`, from the
  naturality `rational_naturality` of the principal points;
- `parabolicCoverSubgroup_subtype`: `parabolicCoverSubgroup` is the linear
  `parabolicQuotientSubgroup F p iU l = U(𝔸) M(F)`.
