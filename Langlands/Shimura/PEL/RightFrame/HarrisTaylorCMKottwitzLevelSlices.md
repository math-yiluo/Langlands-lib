# Level slices of the Harris quotient

This module works on the rational quotient `Q = Λ \ H` of `H = G₁ × G(𝔸_f)`
(`QuotientPoints σ`), where `G₁` is the real norm-one group, `G(𝔸_f)` the finite adelic points
and `Λ = rationalSubgroup σ`. It fixes a topological group `G'` with a topological group
isomorphism `η : G₁ ≃ₜ* G'`, an open subgroup `J` of `G(𝔸_f)` and an element `x ∈ G(𝔸_f)`.
The module cuts out of `Q` the open and closed piece `U_x` lying over the double coset of `x`.
This piece maps onto an arithmetic quotient `Δ_x \ G'`, and the fibres of that map are the
orbits of right translation by `{1} × J`; so `Δ_x \ G'` is the quotient of `U_x` by `J`, not a
copy of `U_x`. Pulling back along this map embeds `L²` of the arithmetic quotient isometrically
and equivariantly into `L²(Q)`.

This is the standard decomposition of a level-`J` adelic quotient into finitely many
arithmetic quotients `Γ_i \ G(ℝ)`. In Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties* (Invent. Math. 108, 1992), §4, printed pp. 660–661, the spectral
side (4.1) is a sum over automorphic representations occurring in `L²` of the adelic quotient.
The level slices relate the level-`J` vectors of that space to the `L²` spaces of the
arithmetic quotients, where real representations such as the norm-one constituents live.
The module is generic in `G'`, `J` and `x`. It proves no finiteness of the number of slices.

## Definitions and results

* `extendByZero μ hs`: for a measurable set `s`, the linear isometry
  `L²(μ|_s) → L²(μ)`, `f ↦ 1_s · f`. `extendByZero_coeFn` gives its almost-everywhere
  formula.
* `continuousOn_image_of_isOpenMap`: if `p` is an open map, `O` is open and `f ∘ p` is
  continuous on `O`, then `f` is continuous on `p '' O`.
* `levelSliceSubgroup σ η J x`, written `Δ_x`: the subgroup of `u ∈ G'` for which some
  `γ ∈ Λ` has `γ.1 = η⁻¹ u` and `x⁻¹ γ.2 x ∈ J`. So `Δ_x` is the image under `η` of the real
  parts of `Λ ∩ (G₁ × x J x⁻¹)`. The subgroup is defined as this image, without assuming
  that a rational element is determined by its real part.
* `discreteTopology_levelSliceSubgroup`: `Δ_x` is discrete when `Λ` is discrete, `J` is
  compact, `G₁` is weakly locally compact and `H` and `G'` are Hausdorff.
* `levelSliceSource σ J x`: the set `G₁ × x J ⊆ H` of points `h` with `x⁻¹ h.2 ∈ J`.
  `levelSlice σ J x`: its image in `Q`, the level slice `U_x`.
* `isOpen_levelSlice` and `isClosed_levelSlice`: the level slice is clopen.
  `mk_mem_levelSlice_iff`: `Λ h ∈ U_x` if and only if `x⁻¹ (γ.2 h.2) ∈ J` for some
  `γ ∈ Λ`. `rightTranslate_real_mem_levelSlice_iff`: right translation by `(a, 1)` preserves
  `U_x` and its complement.
* `levelSliceProj σ η J x : Q → Δ_x \ G'`, the slice projection. It sends `Λ (a, x j)` to
  `Δ_x η(a)`, and it sends points off the slice to the base point. The value is chosen
  through a representative; `levelSliceProj_mk` shows that it equals `Δ_x η(h.1)` for every
  representative `h ∈ G₁ × x J`. Two such representatives of one point of `Q` differ by
  `γ ∈ Λ` with `x⁻¹ γ.2 x ∈ J`, so their real parts differ by an element of `Δ_x`.
  `levelSliceProj_of_notMem` gives the value off the slice.
* `continuousOn_levelSliceProj`: the slice projection is continuous on `U_x`, because its
  pullback `h ↦ Δ_x η(h.1)` is continuous on the open set `G₁ × x J` and the quotient map
  is open. `measurable_levelSliceProj`: it is measurable, as a piecewise function on the open
  set `U_x`.
* `levelSliceProj_rightTranslate`: on `U_x`, `pr (q · (a, 1)) = pr(q) · η(a)`.
  `levelSliceProj_mk_symm` and `levelSliceProj_image`: `pr (Λ (η⁻¹ u, x)) = Δ_x u`, so `pr`
  maps `U_x` onto `Δ_x \ G'`.
* `compactSpace_levelSliceQuotient`: if `Q` is compact, then so is `Δ_x \ G'`, as the image of
  the closed, hence compact, set `U_x` under a map continuous on it.
* `levelSliceMeasure σ η J x ν`, written `m_x`: the push-forward under `pr` of `ν`
  restricted to `U_x`. `measurePreserving_levelSliceProj` records that `pr` carries `ν|_{U_x}`
  to `m_x`. An instance makes `m_x` finite when `ν` is finite.
* `isOpenPosMeasure_levelSliceMeasure`: if `ν` charges nonempty open sets, so does `m_x`.
  For open nonempty `W`, the set `U_x ∩ pr⁻¹ W` is open, since `pr` is continuous on the open
  set `U_x`. It is nonempty, since `pr` maps `U_x` onto the quotient, and its `ν`-measure is
  `m_x(W)`.
* `levelSliceMeasure_rightInvariant`: if right translations by `H` preserve `ν`, then right
  translations by `G'` preserve `m_x`. For `u ∈ G'` put `g = (η⁻¹ u, 1)`. Right translation
  by `g` preserves `U_x`, so it preserves `ν|_{U_x}`. On `U_x`, translating by `u` after `pr`
  equals `pr` after translating by `g`, so the push-forwards agree.
* `levelSliceEmbedding σ η J x ν`, written `E_x`: the linear isometry
  `L²(m_x) → L²(ν)` obtained by composing with `pr` (an isometry
  `L²(m_x) → L²(ν|_{U_x})`) and then extending by zero. `levelSliceEmbedding_coeFn`: `E_x φ`
  is almost everywhere `1_{U_x} · (φ ∘ pr)`.
* `levelSliceEmbedding_rightRegular`: `E_x` intertwines the right regular representation of
  `G'` on `L²(m_x)` at `η a` with the right regular representation of `H` on `L²(ν)` at
  `(a, 1)`. Both sides are almost everywhere `1_{U_x} · (φ ∘ pr ∘ (· (a, 1)))`, using the
  invariance of `U_x` and the equivariance of `pr`.
* `continuous_levelSliceRightRegular_apply`: orbits `u ↦ R(u) φ` of the right regular
  representation on `L²(m_x)` are continuous. This assumes that `Q` is an R₁ space and that
  `ν` is inner regular for compact sets of finite measure and locally finite. Since `E_x` is
  an isometry, it suffices that `u ↦ E_x (R(u) φ) = π(η⁻¹ u, 1) (E_x φ)` is continuous. That is
  the Library's `continuous_quotientRightRegular_apply` for `L²(ν)`, composed with
  `u ↦ (η⁻¹ u, 1)`.

## Proof of `discreteTopology_levelSliceSubgroup`

Take a compact neighbourhood `C` of `1` in `G₁`. The set `K = C × x J x⁻¹` is compact in `H`.
A discrete subgroup of a Hausdorff group is closed, so `Λ` is a closed discrete subset and the
preimage of `K` in `Λ` is finite. Let `T ⊆ G'` be the finite set of the `η(γ.1)` for these
`γ`. If `u ∈ Δ_x` lies in the open set `η(interior C)`, then `u = η(γ.1)` for some `γ` in that
finite preimage, so `u ∈ T`. Hence `η(interior C) \ (T \ {1})` is open in the Hausdorff space
`G'` and meets `Δ_x` only in `1`. A topological group in which `{1}` is open is discrete.
