# Sums over the rational torus of separating sections

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationSum` has two parts. The first
studies the sum `f₀(g) = ∑'_t f(σ(t) g)` over the rational diagonal torus modulo
`H*_{n,k} Z*_k`, by which Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.1, p. 109) pass from sections `f ∈ 𝓕_*(ω')` to elements of `𝓕₀(ω)`; it shows that the sum lies
in `𝓕₀(ω)` when `f` separates the cosets of the rational elements of `H̃_*`. The second proves this
separation property for the restricted tensor products of `KPPlaceSetSeparationVector`. All
declarations are in the namespace `Langlands.KazhdanPatterson`.

The setting is a restricted product cocycle `D` over the tame levels of a number field `K`, the
projection `π = kpNumberFieldAdelicProjection D`, an integer `c`, and a homomorphism
`σ : GL_r(K) → Ẽ` lifting the rational embedding (`hσ`). `dg t` is the diagonal matrix of
`t : Fin r → Kˣ`, and `Q` is the quotient of `Fin r → Kˣ` by `kpRationalPowerCenterTorus D c σ`.

## The sum over the rational torus

- `kpRationalTorusSum D c σ f g = ∑'_{t ∈ Q} f(σ(dg t̂) g)`, where `t̂ = Quotient.out t` is the
  chosen representative of the class `t`.

Let `Hs` be a subgroup of the preimage of the Borel subgroup (`hB`), `ω'` a character of `Hs`
trivial at the elements `σ(dg t)` of `Hs` (`hω'`), and `f` a function with
`f(m e) = ω'(m) δ_B^{1/2}(m) f(e)` for `m ∈ Hs` (`hlaw`).

- `rational_mul_eq_of_mem` (theorem): `f(σ(dg t) e) = f(e)` when `σ(dg t) ∈ Hs`, since
  `ω'(σ(dg t)) = 1` and `δ_B^{1/2}(σ(dg t)) = 1` (`borelHalfModulus_eq_one_of_map_eq_rational`).
- `kpRationalTorusSum_term_mk` (theorem): if `Hs ⊇ H̃_{n,𝔸} Z̃_𝔸` (`kpPowerCenterPreimage D c`), the
  term at the class of `a` is `f(σ(dg a) e)`: the representative differs from `a` by an element of
  `kpRationalPowerCenterTorus D c σ`, whose image lies in `H̃_{n,𝔸} Z̃_𝔸 ⊆ Hs`.
- `eventually_kpRationalTorusSum_eq` (theorem): assume the separation property: there is a
  neighbourhood `Y` of the identity such that `f(g) ≠ 0`, `f(σ(dg t) g y) ≠ 0` and `y ∈ Y` imply
  `σ(dg t) ∈ Hs`. Then near every point `g₀` there are `t₀` and `N ∈ ℂ` with
  `f₀(x) = N f(σ(dg t₀) x)`. Take `V` with `V V ⊆ Y` and the neighbourhood of `g₀` of the `x`
  with `g₀⁻¹ x ∈ V ∩ V⁻¹`. If no term `f(σ(dg t) x₁)` with `x₁` in it is nonzero, the sum vanishes there. Otherwise fix
  such `t₁`, `x₁`, and let `C` be the set of classes `t` with `σ(dg(t̂ t₁⁻¹)) ∈ Hs`. For `x` in
  the neighbourhood, the term at `t ∈ C` equals `f(σ(dg t₁) x)` by `rational_mul_eq_of_mem`, and a
  term at `t ∉ C` vanishes by the separation property applied to `σ(dg t₁) x₁` and `y = x₁⁻¹ x`.
  So `f₀(x) = |C| · f(σ(dg t₁) x)`, with `|C| = Nat.card C`.

  Here `f₀ = kpRationalTorusSum` is Lean's totalized `tsum`, which is `0` for a family that is not
  summable, and `Nat.card C = 0` for an infinite set `C`. The theorem assumes no finiteness of `C`.
  If `C` is infinite and `f(σ(dg t₁) x) ≠ 0`, the terms form a constant nonzero family over the
  infinite set `C`, which is not summable; both sides are then `0`, whereas the analytic sum
  diverges. In the Hilbert-symbol setting of `KPPlaceSetWhittakerSeparationStatement`
  the sum of §II.1, p. 109, is finite. Every class in `C` contributes at `x₁` (its term there is
  `f(σ(dg t₁) x₁) ≠ 0`), and the Library theorem
  `WeilHilbertSymbol.finite_image_mk_kpRationalPowerCenterTorus_of_pureTensor`
  (`KPStarSectionSelmerSupport`) shows that for a pure tensor spherical outside `S` only finitely
  many classes contribute at the points over `diag(q) k`, `q` in a compact set of ideles and `k` in
  the standard maximal compact subgroup. Left invariance of `f` under the lifted unipotent group
  reduces every point to such an Iwasawa representative, so `C` is finite and one finite set of
  classes contributes throughout the neighbourhood. This finiteness argument is not formalized
  here; the proof of the statement does not use it.
- `kpRationalTorusSum_mem_kpEisensteinSections` (theorem): let `ω` be a character of
  `H̃_{n,𝔸} Z̃_𝔸` and `ω'` a character of `Hs ⊇ H̃_{n,𝔸} Z̃_𝔸` with `IsKPStarCharacter`, let
  `H̃_{n,𝔸} Z̃_𝔸` commute with the elements `σ(dg t)`, and let `f ∈ borelInducedFunctions` (for
  `Hs` and `ω'`) have the separation property. Then `f₀ ∈ 𝓕₀(ω)` (`kpEisensteinSections`).
  Continuity and archimedean smoothness are local properties, which `f₀` inherits from the left
  translates of `f` by the previous theorem; finite level holds term by term. The law under `H̃_{n,𝔸} Z̃_𝔸` holds term
  by term, because these elements commute with `σ(dg t)` and `ω'` extends `ω`. Invariance under
  the lifts of the unipotent radicals holds term by term, after conjugating the lift by
  `σ(dg t̂)` (`UnipotentLiftFamily.mul_lift_mul_inv`). Invariance under `σ(dg s)` for rational `s`
  is a reindexing of the sum by the bijection `t ↦ t s` of `Q`, together with
  `kpRationalTorusSum_term_mk`.

## Local separation

- `kpLocalSphericalVector_separation` (theorem): **separation by the spherical vector.** At a tame
  place `v`, let `H ⊆ H̃_v` contain every element of `H̃_v` that lies in the lifted level `L_v`. If
  the spherical vector `kpLocalSphericalVector D hA v H χ` is nonzero at `x` and at `τ x y` with
  `τ ∈ H̃_v` and `y ∈ L_v`, then `τ ∈ H`. Both points lie in its support `H Ñ_v L_v`; writing
  `x = m₁ u₁ k₁` and `τ x y = m₂ u₂ k₂`, the element `s = m₂⁻¹ τ m₁` of `H̃_v` times an element of
  `Ñ_v` lies in `L_v`, so `s ∈ L_v` (`kpLocalTorus_mem_liftedLevel_of_mul`), hence `s ∈ H` and
  `τ = m₂ s m₁⁻¹ ∈ H`.
- `kpLocalCellFactor_separation` (theorem): **separation by a cell factor.** Let `K₀` be a set
  whose elements of the form `s u`, `s ∈ H̃_v`, `u ∈ Ñ_v`, have `s ∈ H`, and let `Y` be a set with
  `l₁ w⁻¹ y w l₂⁻¹ ∈ K₀` whenever `φ(l₁) ≠ 0`, `φ(l₂) ≠ 0` and `y ∈ Y`. If the cell factor
  `g ↦ Φ(e⁻¹ g w)` of `kpLocalCellFactor` is nonzero at `x` and at `τ x y` with `τ ∈ H̃_v` and
  `y ∈ Y`, then `τ ∈ H`. Writing `e⁻¹ x w = h₁ u₁ l₁` and `e⁻¹ τ x y w = h₂ u₂ l₂` with
  `φ(l₁), φ(l₂) ≠ 0`, the element `l₁ (w⁻¹ y w) l₂⁻¹` is `s u` with
  `s = (h₂⁻¹ (e⁻¹ τ e) h₁)⁻¹`, so `e⁻¹ τ e ∈ H` and `τ ∈ H` (`IsKPLocalMaximalAbelian.conj_mem`).

## Global separation

- `exists_nhds_separation_restrictedTensor` (theorem): **separation by a restricted tensor
  product.** Let the lifted levels be open at almost all places, `F` satisfy
  `IsGenuineLocalFactors χ F`, and let open neighbourhoods `Y v` of the identity, containing `L v`
  at almost all places, be such that `F_v(x) ≠ 0`, `F_v(τ x y) ≠ 0`, `τ ∈ H̃_v` and `y ∈ Y v` imply
  `τ ∈ H v`. Then there is a neighbourhood `W` of the identity of the adelic cover such that
  `f(g) ≠ 0`, `f(τ g y) ≠ 0`, `τ ∈ H̃_𝔸` and `y ∈ W` imply `τ ∈ H̃_*`, for
  `f = D.restrictedTensor F`. Here `W` is the image under `D.coverMap` of the box `∏_v Y v`; for
  `τ = D.coverMap x`, `g = D.coverMap a` and `y = D.coverMap b` with `b_v ∈ Y v`, all local factors
  `F_v(a_v)` and `F_v(x_v a_v b_v)` are nonzero, so `x_v ∈ H v` at every place.
- `exists_nhds_separation_restrictedTensor_kpSeparationFactor` (theorem): **separation by the
  separating vector.** For the restricted tensor product of `kpSeparationFactor`, with the places
  outside `S` tame, open lifted levels there, `λ_v` trivial on `L_v ∩ H v` and
  `L_v ∩ H̃_v ⊆ H v` there, and, at each `v ∈ S`, an open neighbourhood `Y_v` of the identity such
  that `φ_v(l₁) ≠ 0`, `φ_v(l₂) ≠ 0`, `y ∈ Y_v` and `l₁ (w_v⁻¹ y w_v) l₂⁻¹ = s u` with `s ∈ H̃_v`,
  `u ∈ Ñ_v` imply `s ∈ H v`, the conclusion of the previous theorem holds. The local hypotheses
  come from `kpLocalCellFactor_separation` at the places of `S` and from
  `kpLocalSphericalVector_separation` with `Y v = L v` outside `S`.

## Separation data at the places of `S`

- `exists_separation_indicator_of_isKPCellFactorization` (theorem): **separation data from a cell
  level.** Under `IsKPCellData q H N N'`, if `K'` is an open subgroup with
  `IsKPCellFactorization H N N' K'`, then with `Y = w K' w⁻¹` every factorization
  `l₁ (w⁻¹ y w) l₂⁻¹ = s u` with `l₁, l₂ ∈ K'`, `y ∈ Y`, `s` over the diagonal torus and `u ∈ N`
  has `s ∈ H`: the left side lies in `K'`, so it is `h u' l` with `h ∈ H`, and the uniqueness of the
  decomposition (`IsKPCellData.eq_of_mul_eq_of_torus`) gives `s = h`.
- `exists_nhds_diag_mul_inv_sub_one_lt` (theorem): for `ε > 0` there are neighbourhoods `W₁`, `W₂`
  of the identity matrix with `‖(X Y Z⁻¹)_{ii} - 1‖ < ε` for `X, Z ∈ W₁` and `Y ∈ W₂`.
- `exists_separation_of_norm_diag_lt` (theorem): **separation data near the identity.** Let
  `q : E → GL_r(𝕜)` be continuous, `N` lie over the upper unitriangular group, and every `s` over
  the diagonal torus whose diagonal entries are within `ε` of `1` lie in `H`. Then there are a
  neighbourhood `W` of the identity matrix and an open neighbourhood `Y` of the identity of `E`
  such that every factorization `l₁ (w⁻¹ y w) l₂⁻¹ = s u` with `q(l₁), q(l₂) ∈ W`, `y ∈ Y`, `s`
  over the diagonal torus and `u ∈ N` has `s ∈ H`: the diagonal of `q(s) q(u)` is that of `q(s)`.
- `exists_isKPCellFactorization_separation_inl` (theorem): **separating cell levels at a finite
  place.** Every neighbourhood of the identity of the local cover at a finite place contains an
  open subgroup `K'` as in `exists_isKPCellFactorization_inl` (cell factorization, `μ` trivial on
  `H ∩ K'`) together with separation data `Y` for the indicator function of `K'`, by
  `exists_separation_indicator_of_isKPCellFactorization` and `isKPCellData_kpLocal`.
- `exists_nhds_separation_inr` (theorem): **separating neighbourhoods at an infinite place.** There
  are a neighbourhood `W` of the identity matrix and an open neighbourhood `Y` of the identity of
  the local cover with the separation property of `exists_separation_of_norm_diag_lt` for `H̃_w`,
  `Ñ_w` and `H`: diagonal elements of `GL_r(K_w)` close to the identity are `n`-th powers
  (`exists_eq_diagonalMatrixUnits_pow`), and elements of `H̃_w` over `n`-th powers lie in `H`
  (`IsKPLocalMaximalAbelian.mem_of_projection_eq_pow`).
