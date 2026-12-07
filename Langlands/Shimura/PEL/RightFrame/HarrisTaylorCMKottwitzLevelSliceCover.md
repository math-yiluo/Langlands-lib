# Level slices detect level-fixed vectors

This module continues `HarrisTaylorCMKottwitzLevelSlices`. As there, `Q = Λ \ H` is the rational
quotient of `H = G₁ × G(𝔸_f)` (`QuotientPoints σ`), `η : G₁ ≃ₜ* G'` is a topological group
isomorphism, `J` is an open subgroup of `G(𝔸_f)` and `x ∈ G(𝔸_f)`. The level slice
`U_x ⊆ Q` is the image of `G₁ × x J`, `pr : Q → Δ_x \ G'` is the slice projection, `m_x` is the
slice measure and `E_x : L²(m_x) → L²(ν)` is the slice embedding `φ ↦ 1_{U_x} · (φ ∘ pr)`.

The module shows that the slice embeddings together see every level-`J` vector: a vector of
`L²(ν)` fixed by the finite right translations `(1, k)`, `k ∈ J`, restricts on each slice to a
vector in the image of `E_x`. When `Q` is compact, such a vector orthogonal to all these images
is zero. This is the `L²` form of the standard decomposition of the level-`J` adelic quotient
into finitely many arithmetic quotients `Γ_i \ G(ℝ)`. In Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties* (Invent. Math. 108, 1992), §4,
printed pp. 660–661, the spectral side (4.1) is a sum over the automorphic representations in
`L²` of the adelic quotient. The level-`J` vectors of such a representation can thus be studied
in `L²` of the arithmetic quotients `Δ_x \ G'`.

The module puts the Borel σ-algebra on `G(𝔸_f)` as a local instance. Where the joint
measurability of `(q, g) ↦ q · (1, g)` is needed, it also assumes that `G(𝔸_f)` is second
countable. The averaging measure `κ` on `G(𝔸_f)` is an arbitrary probability measure that is
invariant under left multiplication by `J` and carried by `J`. A normalized Haar measure
restricted to a compact open `J` is one example; the module does not construct it.

## Definitions and results

* `continuous_finiteRightTranslate`: the map `Q × G(𝔸_f) → Q`, `(q, g) ↦ q · (1, g)`, is
  continuous. The product of the open quotient map `H → Q` with the identity is an open
  quotient map, and the lifted map `(h, g) ↦ Λ (h · (1, g))` is continuous.
* `levelAverage σ κ w`, written `w̃`: the function `q ↦ ∫ w (q · (1, g)) dκ(g)`.
* `levelAverage_rightTranslate`: if left multiplication by each `k ∈ J` preserves `κ`, then
  `w̃ (q · (1, k)) = w̃ q` for every `q` and every `k ∈ J`. Indeed
  `(q · (1, k)) · (1, g) = q · (1, k g)`, and the substitution `g ↦ k g` preserves `κ`.
* `stronglyMeasurable_levelAverage`: if `κ` is a probability measure and `w` is strongly
  measurable, so is `w̃`. This is the measurability of a partial integral of the strongly
  measurable function `(q, g) ↦ w (q · (1, g))` on `Q × G(𝔸_f)`.
* `levelAverage_ae_eq`: let `ν` be a finite measure preserved by all right translations, and let
  `κ` be a probability measure with `κ`-almost every `g` in `J`. If `w ∈ L²(ν)` is fixed by the
  right regular action of every `(1, k)` with `k ∈ J`, then `w̃ = w` holds `ν`-almost everywhere.
* `levelSliceDescent σ η J x w hw`, written `ψ`: for `w : Q → ℂ` with
  `w (q · (1, k)) = w q` for all `q` and all `k ∈ J`, the function on `Δ_x \ G'` given by
  `Δ_x u ↦ w (Λ (η⁻¹ u, x))`. It is well defined: if `u' = η(γ.1) u` with `γ ∈ Λ` and
  `x⁻¹ γ.2 x ∈ J`, then `Λ (η⁻¹ u', x) = Λ (η⁻¹ u, x) · (1, (x⁻¹ γ.2 x)⁻¹)`.
* `levelSliceDescent_levelSliceProj`: `ψ (pr q) = w q` for every `q ∈ U_x`. For
  `q = Λ h` with `h ∈ G₁ × x J` one has `pr q = Δ_x η(h.1)` and
  `Λ h = Λ (h.1, x) · (1, x⁻¹ h.2)` with `x⁻¹ h.2 ∈ J`.
* `measurable_levelSliceDescent`: if `w` is measurable and `Δ_x` is closed in `G'`, with `G'`
  Hausdorff, locally compact and second countable, then `ψ` is measurable. The Library's
  `measurable_quotient_iff` reduces this to the measurability of
  `u ↦ w (Λ (η⁻¹ u, x))`, which is `w` composed with a continuous map.
* `exists_levelSliceEmbedding_ae_eq_indicator`: if `w ∈ L²(ν)` is fixed by every `(1, k)`,
  `k ∈ J`, and `Δ_x` is closed, then some `φ ∈ L²(m_x)` has `E_x φ = 1_{U_x} · w` almost
  everywhere.
* `eq_zero_of_inner_levelSliceEmbedding_eq_zero`: let `Q` be compact, `Λ` discrete, `J`
  compact, `H` Hausdorff and `G₁` weakly locally compact. If `w ∈ L²(ν)` is fixed by every
  `(1, k)`, `k ∈ J`, and `⟪E_x φ, w⟫ = 0` for every `x ∈ G(𝔸_f)` and every
  `φ ∈ L²(m_x)`, then `w = 0`.

## Proof of `levelAverage_ae_eq`

For each `k ∈ J`, the identity `π(1, k) w = w` in `L²(ν)` says that
`w (q · (1, k)) = w q` for `ν`-almost every `q`. Since `κ`-almost every `g` lies in `J`, this
holds for `κ`-almost every `g` and then `ν`-almost every `q`. The set of pairs `(q, g)` where it
holds is measurable, because `w` is measurable and `(q, g) ↦ q · (1, g)` is continuous. So the
two almost-everywhere quantifiers can be exchanged (Mathlib's `Measure.ae_ae_comm`). For
`ν`-almost every `q` the integrand of `w̃ q` then equals the constant `w q` for `κ`-almost every
`g`, and `w̃ q = w q` because `κ` has total mass one.

## Proof of `exists_levelSliceEmbedding_ae_eq_indicator`

Let `w̃` be the level average of (a representative of) `w`, for any `κ` as above; the module
takes `κ` as an argument. By `levelAverage_rightTranslate` the function `w̃` is invariant under
every `(1, k)`, `k ∈ J`, at every point, so its descent `ψ` is defined. By
`stronglyMeasurable_levelAverage` and `measurable_levelSliceDescent` it is measurable. On `U_x`
one has `ψ ∘ pr = w̃`, and `w̃ = w` holds `ν`-almost everywhere. Thus `ψ ∘ pr` agrees with
`w` almost everywhere for `ν` restricted to `U_x`, and so lies in `L²` of that restriction.
Since `m_x` is the push-forward of this restriction under `pr`, the function `ψ` lies in
`L²(m_x)`. Put `φ = ψ`. Then `E_x φ = 1_{U_x} · (ψ ∘ pr)` almost everywhere, and on `U_x` this
equals `w` almost everywhere.

## Proof of `eq_zero_of_inner_levelSliceEmbedding_eq_zero`

Fix `x`. By `discreteTopology_levelSliceSubgroup` the subgroup `Δ_x` is discrete, hence closed.
Choose `φ` with `E_x φ = 1_{U_x} · w` almost everywhere. Pointwise
`⟪1_{U_x} w, w⟫ = ⟪1_{U_x} w, 1_{U_x} w⟫`, so `⟪E_x φ, w⟫ = ‖E_x φ‖²`. The hypothesis
makes this zero, so `E_x φ = 0` and `w = 0` almost everywhere on `U_x`.

Every point `Λ h` of `Q` lies in the slice over `h.2`, since `h.2⁻¹ h.2 = 1 ∈ J`. The slices
are open and `Q` is compact, so finitely many slices cover `Q`. Hence `w` vanishes almost
everywhere on `Q`.
