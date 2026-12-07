# Real representations of the irreducible level-fixed constituents

This module uses the notation of `HarrisTaylorCMKottwitzLevelSlices` and
`HarrisTaylorCMKottwitzLevelSliceCover`. `D` is central simple unitary data over a CM field `F`
with totally real subfield `E`, and `σ = D.rationalInvolution`. `C` is a set of Harris signature
charts for `D`. `G₁ = normOne σ` is the norm-one part of the real group `G(ℝ) = σ.Points ℝ`, and
`H = G₁ × G(𝔸_f)`. `Λ` is the rational subgroup and `Q = Λ \ H`. The measure `ν` on `Q` is
compatible with the Haar measure `μH` on `H` and the counting measure on `Λ` (`hν`). `V = L²(ν)`
carries the right regular representation of `H`. Given a proof `hpos` that the similitude
multiplier is positive on `G₁`, `η = harrisNormOneChart D C hpos : G₁ ≃ₜ* G'` is the Harris
chart onto the Harris unitary group `G'` at the distinguished real place. For a compact open
subgroup `J` of `G(𝔸_f)` and `x ∈ G(𝔸_f)`, `Δ_x ⊆ G'` is the level slice subgroup, `m_x` the
slice measure on `Δ_x \ G'` and `E_x : L²(m_x) → V` the slice embedding.

The real translations `α a = π(a, 1)`, `a ∈ G₁` (`quotientRealAction`), act on `V` and preserve
the level-`J` vectors `quotientLevelFixed σ μH ν hν J`, the vectors fixed by every `(1, k)` with
`k ∈ J`. Let `W` be a nonzero closed subspace of level-`J` vectors that is invariant and
irreducible under `α`. Some slice embedding `E_x` is not orthogonal to `W`. Schur's lemma then
carries `W` isometrically and equivariantly onto an irreducible closed invariant subspace of
`L²(Δ_x \ G')`, and the Library's `constituentRealRepresentation` makes that subspace a
`RealRepresentation`. If the central norm-one points act on `W` through a character `χ` of the
centre of `G(ℝ)`, this representation has central character `χ`. Traces of integrated real tests
on it are traces of the same integrated tests on `W`.

This is the step from the automorphic spectrum to the real components in the spectral side
(4.1) of Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*
(Invent. Math. 108, 1992), §4, printed pp. 660–661. There the traces of real test functions
enter through the real components of the automorphic representations occurring in `L²` of the
adelic quotient. This module realizes the irreducible level-`J` constituents of `L²(Q)` under
`G₁` as `RealRepresentation`s on `L²` of the arithmetic quotients `Δ_x \ G'`.

The module puts the Borel σ-algebra on `G(𝔸_f)` as a local instance, as
`HarrisTaylorCMKottwitzLevelSliceCover` does, and assumes `G(𝔸_f)` second countable and locally
compact, `H` Hausdorff, locally compact and second countable, `Λ` discrete and `Q` compact.

## Definitions and results

* `exists_levelProbability K hK`: a compact open subgroup `K` of a locally compact group with
  its Borel σ-algebra carries a probability measure `κ` such that left multiplication by each
  `k ∈ K` preserves `κ` and `κ`-almost every point lies in `K`. Take
  `κ = μ(K)⁻¹ · μ|_K` for a Haar measure `μ`. Here `0 < μ(K) < ∞` because `K` is open and
  compact, and `μ|_K` is invariant under left multiplication by elements of `K` because
  `μ` is left invariant and `k⁻¹ K = K`.
* `hasCentralCharacter_of_normOne σ τ χ hτ hz`: let `τ` be a continuous linear action of
  `G(ℝ)` in which every `g` acts as `χ(scalarCentral σ (scale σ g))` times the action of its
  norm-one part `normalized σ g`. If every central norm-one point `z` acts by `χ(z)`, then `τ`
  has central character `χ`. For central `z`, the norm-one part of `z` is the central element
  `z₁ = (scalarCentral σ (scale σ z))⁻¹ z`. So `z` acts by
  `χ(scalarCentral σ (scale σ z)) χ(z₁) = χ(z)`.
* `extendNormOneAction_apply_normalized σ χ π g v`: in the Library's extension
  `extendNormOneAction σ χ π` of a norm-one action `π`, every `g` acts as
  `χ(scalarCentral σ (scale σ g))` times the extended action of `normalized σ g`. This combines
  the Library's `extendNormOneAction_apply` and `extendNormOneAction_apply_normOne`.
* `exists_realRepresentation_of_linearIsometry D C hpos L β W hW hWirr hW0 U hU χ s hχ hχ' hω`:
  let `L` be a Harris quotient `L²` package for a discrete subgroup `Δ` of `G'` with compact
  quotient, and let `β` be a representation of `G₁` on a Hilbert space `X`. Let `W ≤ X` be a
  nonzero complete subspace, invariant and irreducible under `β`, on which each central norm-one
  point `z` acts by `χ(z)` (`hω`). Let `U : W → L²(L.measure)` be a linear isometry
  intertwining `β` with `L.rightAction ∘ η` (`hU`). Let `χ` be a continuous character of the
  centre of `G(ℝ)` with derivative `s` along the positive real scalars (`hχ`, `hχ'`). Then
  there is a `RealRepresentation.{0, 0, 0, 0} D C` with central character `χ` together with a
  unitary equivalence `e` from `W` to its space with `e (β a y) = ρ(a) (e y)` for `a ∈ G₁`.
* `levelSliceQuotientL2 D C μH ν hν J hpos x` (definition): the Library's
  `harrisUnitaryQuotientL2OfInvariantMeasure` for `Δ_x \ G'` with the slice measure `m_x`. Its
  right invariance is `levelSliceMeasure_rightInvariant`, and the continuity of its orbit maps is
  `continuous_levelSliceRightRegular_apply`.
* `exists_inner_levelSliceEmbedding_ne_zero D C μH ν hν J hpos hJ hwJ hw0`: for compact `J`
  and a nonzero level-`J` vector `w`, there are `x ∈ G(𝔸_f)` and `φ ∈ L²(m_x)` with
  `⟪E_x φ, w⟫ ≠ 0`.
* `exists_realRepresentation_levelFixed D C μH ν hν J hpos hJ W hWJ hW0 hW hWirr χ s hχ hχ' hω`:
  let `J` be compact and `W ≠ 0` a complete subspace of level-`J` vectors, invariant and
  irreducible under `α`, on which each central norm-one point `z` acts by `χ(z)`. Let `χ` be
  continuous with derivative `s` along the positive real scalars. Then there is a
  `RealRepresentation.{0, 0, 0, 0} D C` with central character `χ` and a unitary equivalence
  `e` from `W` to its space with `e (α a y) = ρ(a) (e y)` for `a ∈ G₁`.
* `exists_realRepresentation_traceClass_levelFixed`: under the same hypotheses, for every
  measure `μ₁` on `G₁` and every function `f` on `G(ℝ)`, there is such a representation `ρ` with
  central character `χ` with the following property. Whenever `ρ.HasTrace μ₁ f c`, there is a
  trace-class operator `T` on `W` with trace `c` such that, for every `y ∈ W`, the function
  `a ↦ f(a) · α(a) y` is `μ₁`-integrable and `T y = ∫ f(a) · α(a) y dμ₁(a)`.

## Proof of `exists_realRepresentation_of_linearIsometry`

The Library's `isClosed_range_linearIsometry`, `range_linearIsometry_invariant`,
`range_linearIsometry_ne_bot` and `range_linearIsometry_irreducible` show that the range `H'` of
`U` is a nonzero closed subspace of `L²(L.measure)`. It is invariant and irreducible under
`β ∘ η⁻¹`, which is right translation on `G'`. Invariance under `L.rightAction g` follows by
writing `g = η(η⁻¹ g)`. So `constituentRealRepresentation` applies to `H'` and gives `ρ`. By
`constituentRealRepresentation_action_normOne`, `ρ(a)` is the restriction of
`L.rightAction (η a)` to `H'` for `a ∈ G₁`. Thus `e = linearIsometryRangeEquiv U` intertwines
`β` with `ρ` on `G₁` by `hU`.

The action of `ρ` is the extension `extendNormOneAction σ χ` of its norm-one action, so
`extendNormOneAction_apply_normalized` gives the first hypothesis of
`hasCentralCharacter_of_normOne`. For the second, write a vector of `H'` as `e y`. For a central
norm-one point `z`, `hω` gives `β z y = χ(z) y`, so `ρ(z) (e y) = e (β z y) = χ(z) · e y` by
the intertwining property and the linearity of `e`. Hence `ρ` has central character `χ`.

## Proof of `exists_inner_levelSliceEmbedding_ne_zero`

`exists_levelProbability` gives a probability measure `κ` on `G(𝔸_f)` that is invariant under
left multiplication by `J` and carried by `J`. If `⟪E_x φ, w⟫ = 0` for all `x` and `φ`, then
`eq_zero_of_inner_levelSliceEmbedding_eq_zero` from `HarrisTaylorCMKottwitzLevelSliceCover`
gives `w = 0`. Its hypotheses are the compactness of `Q` and `J`, the discreteness of `Λ`, the
right invariance of `ν`, and the local compactness of `G₁`, which is `locallyCompactSpace_normOne`.

## Proof of `exists_realRepresentation_levelFixed`

Choose a nonzero `w ∈ W`. By `exists_inner_levelSliceEmbedding_ne_zero` there are `x` and `φ`
with `⟪E_x φ, w⟫ ≠ 0`. Let `L = levelSliceQuotientL2 D C μH ν hν J hpos x` and
`β = L.rightAction ∘ η`. The slice embedding intertwines `β` with `α`
(`levelSliceEmbedding_rightRegular`). `α` is unitary by `inner_quotientRealAction`, and `β` is
unitary by the inner-product preservation of `L`. So the Library's
`exists_linearIsometry_intertwining_of_inner_ne_zero` (Schur's lemma) gives a linear isometry
`U : W → L²(m_x)` intertwining `α` with `β`. The subgroup `Δ_x` is discrete
(`discreteTopology_levelSliceSubgroup`, as `J` is compact) with compact quotient
(`compactSpace_levelSliceQuotient`). Then `exists_realRepresentation_of_linearIsometry` with
`X = V` and `β = α` gives the result.

## Proof of `exists_realRepresentation_traceClass_levelFixed`

Take `ρ` and the unitary equivalence `e` of `exists_realRepresentation_levelFixed`. The
Library's `exists_integral_traceClass_of_linearIsometryEquiv` moves a trace-class integrated
operator with trace `c` along `e`. Since `e` intertwines `α` on `W` with `ρ` on `G₁`, it turns
the operator `y ↦ ∫ f(a) · ρ(a) y dμ₁(a)` on the space of `ρ` into a trace-class operator on
`W` with the same trace, given by integrating `f` against `α`.

## Sources

* R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §4, printed pp. 660–661, equation (4.1).
