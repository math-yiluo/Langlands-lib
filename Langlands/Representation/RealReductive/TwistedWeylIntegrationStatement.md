# The Weyl integration formula for twisted conjugation at a compact twisted torus

Module `Langlands.Representation.RealReductive.TwistedWeylIntegrationStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`TwistedWeylIntegrationStatement n`, and does not prove it. It is the item S11.1″ of the
design note `notes/representation/real-reductive-groups-design.md` (WP11), one of the
geometric inputs of steps (2) and (3) of the computation of the twisted orbital integrals of
Lefschetz functions (S11.1). It uses the vocabulary of the module
`Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` (namespace
`Langlands.Shimura.ClozelRealPlace`): `MatrixAlgebra n = Unit → M_n(ℂ)`,
`ComplexGroup n = GL_n(ℂ)` with its Borel measurable structure, `compactInvolution n` (whose
unitary group is `U(n)`), `IsRegular` and `twistedCentralizerLie`; `twistedCentralizer` and
`IsTwistedConjugate` come from `Langlands.TraceFormula`, and `σ.twistedNorm`,
`σ.twistLinear` from `Langlands.Shimura.Unitary.UnitaryTwistedNorm`.

## Statement

- **The involution.** As in `TwistedConjugacyInKStatement`: `σ(X) = J X* J` with `J`
  Hermitian (hence `J² = 1`), `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), which preserves `U(n)`, and
  the norm `N t = t θ(t)` (`σ.twistedNorm t`).
- **The twisted torus.** `δ₀ ∈ U(n)` with `N δ₀` regular semisimple;
  `T = twistedCentralizer σ.inverseUnits δ₀ = {x | x⁻¹ δ₀ θ(x) = δ₀}`; its Lie algebra is
  `𝔱 = twistedCentralizerLie σ δ₀ = {X | X + δ₀ σ(X) δ₀⁻¹ = 0}`; `dt` is a Haar measure on
  `T`. The group `T` is compact, abelian and contained in `U(n)` (see Route). The family
  `t δ₀`, `t ∈ T`, is the twisted torus through `δ₀`.
- **The Jacobian on `GL_n(ℂ)`.** On the real Lie algebra `𝔤 = M_n(ℂ)` the differential of
  `x ↦ (t δ₀) θ(x) (t δ₀)⁻¹` is `Ad(t δ₀ ⋊ θ) X = −(t δ₀) σ(X) (t δ₀)⁻¹`, so
  `1 − Ad(t δ₀ ⋊ θ) = 1 + σ.twistLinear (t δ₀)`. Let `D(t)` be the absolute value of the
  coefficient of `X^{dim 𝔱}` in the characteristic polynomial of this real-linear map
  (`LinearMap.charpoly`). The map is semisimple, being the identity minus an element of the
  compact group `U(n) ⋊ ⟨θ⟩` acting orthogonally for `Re tr(X Y*)`. At regular `t δ₀` its
  kernel is the Lie algebra of the twisted centralizer of `t δ₀`, which contains `𝔱` and has
  the same dimension. So `D(t) = |det(1 − Ad(t δ₀ ⋊ θ) | 𝔤/𝔱)|` there.
- **The multiplicity on `GL_n(ℂ)`.** `w(t)` is the number (`Nat.card`) of `s ∈ T` with `s δ₀`
  twisted conjugate to `t δ₀` under `GL_n(ℂ)`. At regular `t δ₀` it is finite.
- **(a) Formula on `GL_n(ℂ)`.** Let `μG` be a Haar measure on `GL_n(ℂ)`, and let `f` be
  continuous and compactly supported, with support in the set of twisted conjugates (under
  `GL_n(ℂ)`) of the points `t δ₀` with `N(t δ₀)` regular. Then
  `dt(T) ∫ f dμG = ∫_T D(t) w(t)⁻¹ (∫ f(x⁻¹ t δ₀ θ(x)) dμG(x)) dt(t)`.
- **(b) Formula on `U(n)`.** Let `μK` be a Haar measure on `K = U(n)`, with Lie algebra
  `𝔨 = ker(1 + (compactInvolution n).linear) = {X | X + X* = 0}`. Let `A t : 𝔨 → 𝔨` be the
  restriction of `1 + σ.twistLinear (t δ₀)` to `𝔨` for every `t ∈ T`. The statement
  quantifies over a family `A` with this property, which exists and is unique, because
  `Ad(t δ₀ ⋊ θ)` preserves `𝔨`. Let `D_K(t)` be the absolute value of the coefficient of
  `X^{dim 𝔱}` in the characteristic polynomial of `A t`, which is
  `|det(1 − Ad(t δ₀ ⋊ θ) | 𝔨/𝔱)|` at regular points. Let `w_K(t)` be the number of `s ∈ T`
  with `s δ₀` twisted conjugate to `t δ₀` under `U(n)`. For every `f` continuous on `U(n)`
  whose support in `U(n)` lies in the set of twisted `U(n)`-conjugates of the points `t δ₀`
  with `N(t δ₀)` regular,
  `dt(T) ∫_K f dμK = ∫_T D_K(t) w_K(t)⁻¹ (∫_K f(y⁻¹ t δ₀ θ(y)) dμK(y)) dt(t)`.

The inner integrals are `dt(T)` times the integrals over `T \ GL_n(ℂ)` and `T \ U(n)` for
the quotient measures. The integrands are left `T`-invariant, since `T` is abelian and fixes
`δ₀` under twisted conjugation, so `s⁻¹ t δ₀ θ(s) = t δ₀` for `s ∈ T`. So (a) and (b) are the
usual forms `∫ f = ∫_T D w⁻¹ ∫_{T \ G} f(ẋ⁻¹ t δ₀ θ(ẋ)) dẋ dt` of the Weyl integration formula
for the map `T \ G × (T δ₀)^reg → G`. Both sides of each identity are linear in `dt` and in
`μG` (resp. `μK`), and `D` is independent of the choice of bases, so no normalization of the
measures is needed.

## Sources

- Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2 (2012), §1.1
  (printed p. 3: `F` a local field of characteristic zero) and §4.1, *La formule de Weyl*
  (printed pp. 102–103), prints the twisted Weyl integration formula for a twisted space
  `G̃` over a connected reductive group `G` over `F`:
  `∫_{G̃(F)} f = ∑_{T̃} |W^G(T̃)|⁻¹ ∫_{T̃(F)/(1−θ)(T(F))} ∫_{T^θ(F) \ G(F)} f(x⁻¹ γ x) dx
  D^{G̃}(γ) dγ` for `f ∈ C_c^∞(G̃(F))`. The sum runs over representatives of the classes of
  twisted maximal tori `T̃ = T γ`, with `θ` the action of `ad γ` on `T`. The quotient
  `T̃(F)/(1−θ)(T(F))` is the set of `T(F)`-conjugacy classes in `T̃(F)`, with the measure
  for which `t ↦ t γ` on `T^{θ,0}(F)` preserves measures locally, and
  `W^G(T̃) = Norm_{G(F)}(T̃)/T(F)`. Finally,
  `D^{G̃}(γ) = |det(1 − ad γ | 𝔤/𝔤_γ)|`.
- Clozel–Labesse 1999 (Appendice A of Labesse, *Cohomologie, stabilisation et changement de
  base*, Astérisque 257), proof of Théorème A.1.1, printed p. 121, uses this change of
  variables at a compact twisted torus in the computation of the twisted orbital integrals
  of Lefschetz functions: `(x, k) ↦ x⁻¹ k θ(x)`, with normal Jacobian
  `det(1 − k ⋊ θ | 𝔤/𝔨)`.

The statement is derived from Waldspurger's formula with `F = ℝ` as follows.

- *(a).* Take `G = GL_n(ℂ)` (as the real points of the restriction of scalars of `GL_n`) and
  `G̃ = G ⋊ θ`. For `γ = t δ₀ ⋊ θ` with `t δ₀` regular, the group `G_γ` is `T`, and
  Waldspurger's torus is the maximal torus `T_W` of `GL_n(ℂ)` centralizing `T`, isomorphic
  to `(ℂ^×)^n` with `T = U(1)^n`. The action `Ad(δ₀) ∘ θ` of `γ` on `T_W` fixes `T` and
  inverts `exp(i𝔱)`, so `θ` acts on `T_W` by `z ↦ 1 / z̄` in each coordinate. So `T_W^θ = T` is the compact torus
  `U(1)^n`, and `(1 − θ)(T_W)` is the positive part `(ℝ_{>0})^n`. The quotient
  `T̃/(1−θ)(T_W)` is therefore represented, one to one, by the points `t δ₀`, `t ∈ T`, with
  the measure `dt`. At a strongly regular `t δ₀` the points `s δ₀` twisted conjugate to it
  form one free orbit of `W^G(T̃)`, so `w(t) = |W^G(T̃)|`. The points that are regular but
  not strongly regular form a null set. As `𝔤_γ = 𝔱` at regular points,
  `D^{G̃}(t δ₀) = D(t)`. A strongly regular element lies in exactly one twisted maximal
  torus, so for `f` supported in the twisted conjugates of the regular `t δ₀`, only the class
  of `T̃` contributes. The inner integral over `T \ G` is `dt(T)⁻¹` times the inner integral
  of (a). The formula extends from `C_c^∞` to continuous `f` with this support by uniform
  approximation with supports in a fixed compact subset of the regular image, using the
  properness of the Route.
- *(b).* Take `G = U(n)` and the restriction of `θ`, which is `y ↦ J y J`. This is an
  automorphism of the compact real group `U(n)`, and it defines a twisted space. Its torus
  for `γ = δ₀ ⋊ θ` is `T` itself, on which `θ` acts trivially, since `T` fixes `δ₀` under
  twisted conjugation. So the quotient is `T δ₀` with `dt`, and `w_K(t) = |W^K(T̃)|` at
  strongly regular points. Equivalently, `y⁻¹ k θ(y) J = y⁻¹ (k J) y`, so right translation by
  `J` turns twisted conjugation on `U(n)` into ordinary conjugation. Then (b) is Weyl's
  integration formula on `U(n)` for the maximal torus `T`, the centralizer of the regular
  element `u = δ₀ J` (with `u² = N δ₀`), in the variable `t u`.

## Route

- `T` is compact, abelian and contained in `U(n)`. If `x ∈ T` then `x⁻¹ N δ₀ x = N δ₀`
  (the norm changes by conjugation under twisted conjugation), so `T` lies in the centralizer
  of the regular semisimple `N δ₀`, a maximal torus of `GL_n(ℂ)`, and `T` is abelian. Write
  `x = y exp(X)` with `y ∈ U(n)` and `X` Hermitian. The route of
  `TwistedConjugacyInKStatement`, applied with `k = k' = δ₀`, gives `y ∈ T` and
  `X = Ad(δ₀) dθ X`, that is, `X` is a Hermitian fixed vector of `Ad(δ₀ ⋊ θ)`. By the
  argument of `TwistedOrbitProperStatement` (with `u = δ₀ J` and `u² = N δ₀` regular), the
  only such vector is `X = 0`. So `T ⊆ U(n)`, and `T` is compact as a closed subgroup of
  `U(n)`.
- The map `Φ(ẋ, t) = x⁻¹ t δ₀ θ(x)` on `T \ G × (T δ₀)^reg` is a submersion. In the chart
  `y ↦ y t δ₀`, its differential at `(1, t)` is `(X, H) ↦ (Ad(t δ₀ ⋊ θ) − 1) X + H` on
  `𝔤/𝔱 ⊕ 𝔱`, with Jacobian `D(t)`. By `G`-equivariance the same holds at every point. Its
  fibre over a point of its image `t δ₀` has `w(t)` points, and its image `Ω` is open.
- `Φ` is proper as a map to `Ω`; it is not proper as a map to `G`. For example, for `n = 2`,
  `J = 1` and `δ₀ = diag(1, i)`, the points `diag(1, e^{i/m})` of the image form, with their
  limit `1`, a compact subset of `G`. Their parameters `t_m = diag(1, −i e^{i/m})` tend to
  a point with singular norm. Let `Q ⊂ Ω` be compact. If `Φ(ẋ, t) ∈ Q`, then `N(t δ₀)` is
  conjugate to `N(Φ(ẋ, t))`, because the norm changes by conjugation under twisted
  conjugation. So the characteristic polynomial of `N(t δ₀)` lies in the compact set `P` of
  the characteristic polynomials of the norms of the points of `Q`. Every polynomial in
  `P` is separable, since a point of `Ω` has a regular norm. The set `C` of the `t δ₀`,
  `t ∈ T`, with characteristic polynomial of `N(t δ₀)` in `P` is closed in the compact set
  `T δ₀ ⊆ U(n)`, hence compact, and every point of it has a regular norm. By
  `TwistedOrbitProperStatement`, applied to `C` and `Q`, the parameters `(x, t)` over `Q`
  form a compact set. The change of variables formula for this finite covering of `Ω`
  gives (a). For (b)
  the same argument runs on the compact group `U(n)`, with `𝔨/𝔱` and twisted conjugacy
  under `U(n)`.

## Use

In step (3) of the computation of the twisted orbital integrals of a Lefschetz function at
a point with regular elliptic norm (S11.1), (a) writes the pairing of the function with a
twisted-class-invariant test function `B` as an integral of its twisted orbital integrals
over the twisted torus, and (b) computes the limit integral over `U(n)` in the same
coordinates. By `TwistedConjugacyInKStatement`, `w = w_K`.
