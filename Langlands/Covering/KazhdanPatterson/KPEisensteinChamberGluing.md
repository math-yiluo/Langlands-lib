# Continuations of the Kazhdan–Patterson Eisenstein series agree with the series on the chamber

Module `Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing`. The identity theorem is in
the namespace `Langlands.Analysis.Meromorphic`. The other results are in `Langlands.KazhdanPatterson`.

Let `f ∈ 𝓕₀(ω)` be a section with real exponent `l`, and let `F` be the flat family through `f`. A
continuation of the Eisenstein series is a family `E'` of functions on the cover, indexed by
`ν ∈ ℂʳ`, with two properties. First, `E' ν = E(·, F ν)` for `Re ν` sufficiently regular
(`IsKPEisensteinContinuation`). Second, `ν ↦ E' ν g` is meromorphic with one domain of holomorphy
`U` for every `g`. The module proves that `E' ν = E(·, F ν)` for every `ν ∈ U` in the convex open set
`kpEisensteinConvergenceSet l` where `l + Re ν` is dominant. It follows that the series and `E'`
glue to a meromorphic function with domain `U ∪ kpEisensteinConvergenceSet l`. The module proves
the same for continuations `M'` of the normalized intertwining integrals `M(w, ν) f`
(`IsKPIntertwiningContinuation`).

## Setting

The variables of the section `General` of `KPEisensteinSeries.lean`: cocycle data `D` for the tame
level with coefficient group `A`, the parameter `c`, the topologies of the local covers, `hOpen`,
`hπ`, `hA`, and the rational lift `σ` with `hσ`. The topology on the cover is `D.adelicTopology`,
and `μ` is a measure on `𝔸_K` with the Borel σ-algebra. In the results on the cover, `ω` is a
quasicharacter of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`, `l` is its
real exponent (`IsKPEisensteinExponent D c ω l`), `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`,
and `F` is a flat family through `f` (`IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F`).
The predicates `IsKPRegularParameter`, `IsKPEisensteinContinuation` and
`IsKPIntertwiningContinuation` are those of `KPCoverEisensteinInstance.lean`. Meromorphy is
`IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)` of `Langlands.Analysis.Meromorphic.AnalyticSystems`: an open dense
domain of holomorphy, and local quotients of holomorphic functions on connected open sets.

## Definition

- `kpChamberGlue l S T` (namespace `Langlands.KazhdanPatterson`), for `l : Fin r → ℝ` and two
  families `S T : ℂʳ → X → ℂ` of functions on a type `X`: the family whose member at `ν` is `S ν`
  if `ν ∈ kpEisensteinConvergenceSet l` and `T ν` otherwise. Membership is decided classically.
  With `S` the Eisenstein series (or the normalized intertwining integral) of a flat family and
  `T` a continuation, this is the continuation that equals the convergent series on the whole
  chamber.

## Results

Identity theorem (namespace `Langlands.Analysis.Meromorphic`, scalar functions on a complex normed
space `E`):

- `eqOn_of_differentiableOn_of_isMeromorphicOn`: let `S` be complex differentiable on a
  preconnected open set `C`, and let `f` be meromorphic with domain of holomorphy `U`. Assume that
  `S s = f s` for every `s ∈ V ∩ U`, where `V ⊆ C` is open and nonempty. Then `S s = f s` for
  every `s ∈ C ∩ U`.

The chamber of convergence (any `r`):

- `convex_kpEisensteinConvergenceSet l`: the set `kpEisensteinConvergenceSet l` is convex.
- `isOpen_setOf_isKPRegularParameter R₀`: the set of `R₀`-regular parameters
  (`Re νᵢ - Re νᵢ₊₁ > R₀` for consecutive coordinates) is open.
- `exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l R₀`: some `R₀`-regular parameter
  lies in `kpEisensteinConvergenceSet l`.
- `isOpen_kpEisensteinConvergenceSet_inter_regular l R₀`: the intersection of the two sets is open
  and nonempty.
- `kpChamberGlue_of_mem`, `kpChamberGlue_of_notMem`: the glued family is `S ν` on
  `kpEisensteinConvergenceSet l` and `T ν` off it.
- `kpChamberGlue_of_mem_of_eq`: if `S ν = T ν` for every `ν ∈ kpEisensteinConvergenceSet l` with
  `ν ∈ U`, then the glued family is `T ν` for every `ν ∈ U`.
- `isMeromorphicOn_kpChamberGlue`: assume that `ν ↦ T ν g` is meromorphic with domain `U` and
  `ν ↦ S ν g` is complex differentiable on `kpEisensteinConvergenceSet l`, for every `g`, and that
  `S ν = T ν` for every `ν ∈ kpEisensteinConvergenceSet l` with `ν ∈ U`. Then
  `ν ↦ kpChamberGlue l S T ν g` is meromorphic with domain `U ∪ kpEisensteinConvergenceSet l`, for
  every `g`.

On the Kazhdan–Patterson cover:

- `kpEisensteinSeries_eq_of_isKPEisensteinContinuation`: let `E'` be a continuation of the
  Eisenstein series of `f` (`IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D)
  (kpEisensteinSeries D σ) f E'`) such that `ν ↦ E' ν g` is meromorphic with domain `U` for every
  `g`. Then `kpEisensteinSeries D σ (F ν) = E' ν` for every `ν ∈ kpEisensteinConvergenceSet l` with
  `ν ∈ U`.
- `isMeromorphicOn_kpChamberGlue_kpEisensteinSeries`: under the same hypotheses, the glued family
  `kpChamberGlue l (fun ν => kpEisensteinSeries D σ (F ν)) E'` equals `E' ν` for every `ν ∈ U`, and
  its value at every `g` is meromorphic in `ν` with domain `U ∪ kpEisensteinConvergenceSet l`.
- `differentiableOn_kpNormalizedIntertwining_flatBorelFamily`: for a finite coefficient group `A`
  and a Haar measure `μ` of covolume one (`IsCovolumeOneAdeleHaar μ`), every permutation `w` and
  every `g`, the function `ν ↦ kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν g` is complex
  differentiable on `kpEisensteinConvergenceSet l`. This function is
  `I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}` for an Iwasawa diagonal `t` of the image of `g`, that is, the
  normalized intertwining operator `M(w, ν) f` at `g`.
- `kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation`: assume that
  `I_w (F' ν) g = ∏ᵢ ‖tᵢ‖^{(wν)ᵢ} · M' ν g` for every `R₀`-regular `ν`, every flat family `F'`
  through `f`, every `g` and every Iwasawa diagonal `t` of the image of `g`. Then
  `kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν = M' ν` for every `R₀`-regular `ν`. No
  integrability is assumed.
- `kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation_of_mem`: for finite `A`, `μ` of
  covolume one and a permutation `w`, let `M'` be a continuation of the intertwining integral
  (`IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D) (borelIntertwiningIntegral …
  μ w) w f M'`) such that `ν ↦ M' ν g` is meromorphic with domain `U` for every `g`. Then
  `kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν = M' ν` for every
  `ν ∈ kpEisensteinConvergenceSet l` with `ν ∈ U`.
- `isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining`: under the same hypotheses, the glued
  family `kpChamberGlue l (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν) M'`
  equals `M' ν` for every `ν ∈ U`, and its value at every `g` is meromorphic in `ν` with domain
  `U ∪ kpEisensteinConvergenceSet l`.

## Proofs

- Identity theorem. This is `eq_of_hasLocalDenominators` of
  `Langlands.Analysis.Meromorphic.ContinuationUniqueness`, applied on `Ω = C` with domains `C`
  (for `S`) and `U` (for `f`). The function `S` has the local denominator `1` on a ball in `C`
  around each point. The function `f` has the local quotients given by its meromorphy. The domain
  `U` is dense, so `C ⊆ closure U`. The two functions agree near a point of `V`, because `V` is
  open.
- Convexity. Each condition `1 < (l i + Re νᵢ) - (l j + Re νⱼ)` is a strict affine inequality in
  `Re ν`. For a convex combination `a x + (1 - a) y`, the left side is the same combination of the
  values at `x` and `y`. If `a = 0`, the combination is `y`. Otherwise the combination of two
  values above `1` with weights `a > 0` and `1 - a ≥ 0` is above `1` (`nlinarith`).
- Openness of the regular set. It is a finite intersection of sets
  `{ν | j = i + 1 → R₀ < Re νᵢ - Re νⱼ}`. Each is either the whole space or an open strict
  inequality between continuous functions. The proof is that of
  `isOpen_kpEisensteinConvergenceSet`.
- A regular point in the chamber. Take `νᵢ = -M i` with `M = |R₀| + 2 + 2 ∑ₖ |l k|`. For
  consecutive `i`, `j = i + 1`, we get `Re νᵢ - Re νⱼ = M > R₀`. Also
  `(l i - M i) - (l j - M j) = l i - l j + M ≥ |R₀| + 2 > 1`, since `|l i|, |l j| ≤ ∑ₖ |l k|`.
- Agreement with the series. The series `ν ↦ E(g, F ν)` is complex differentiable on the convex,
  hence preconnected, open set `kpEisensteinConvergenceSet l`
  (`differentiableOn_kpEisensteinSeries_flatBorelFamily`). It equals `E' ν g` on the nonempty open
  set of `R₀`-regular parameters in that set. The identity theorem then applies at every `g`.
- Gluing. At every `g`, `ν ↦ kpChamberGlue l S T ν g` is the function `Set.piecewise` of
  `ν ↦ S ν g` and `ν ↦ T ν g` on `kpEisensteinConvergenceSet l`. The theorem
  `isMeromorphicOn_piecewise_of_eqOn` of
  `Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction` applies to it: a function
  meromorphic with domain `U` that agrees on `C ∩ U` with a function holomorphic on the open set
  `C` glues with it to a function meromorphic with domain `U ∪ C`. Here
  `C = kpEisensteinConvergenceSet l`. On `U`, the glued family is `T` by the agreement on the
  chamber (`kpChamberGlue_of_mem_of_eq`).
- Holomorphy of `M(w, ν) f`. By definition, `kpNormalizedIntertwining D … μ w (F ν) ν g` is the
  product of `∏ᵢ ‖tᵢ‖^{-(wν)ᵢ}`, for the chosen Iwasawa diagonal `t` of the image of `g`, and
  `I_w (F ν) g`. The first factor is entire in `ν` (`differentiable_borelHeightCharacter` composed
  with the linear map `ν ↦ -wν`). The second is differentiable on the chamber
  (`differentiableOn_borelIntertwiningIntegral_flatBorelFamily`).
- Agreement of `M'` at regular parameters. For an Iwasawa diagonal `t` of the image of `g`, the
  hypothesis gives `I_w (F ν) g = ∏ᵢ ‖tᵢ‖^{(wν)ᵢ} M' ν g`. The theorem
  `borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining` gives
  `I_w (F ν) g = ∏ᵢ ‖tᵢ‖^{(wν)ᵢ} kpNormalizedIntertwining … (F ν) ν g`. The factor is nonzero
  (`borelHeightCharacter_ne_zero`), so it cancels.
- Agreement of `M'` on the chamber and gluing. The proofs are those for the series, with the two
  previous results in place of the holomorphy and the regular agreement of the series.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, printed pp. 109–111,
continue the Eisenstein series `E(g, ω, f₀)` and the normalized intertwining operators from the
region of convergence, where `σ(ω) - ρ` is dominant, to meromorphic functions of `ω`. The module
proves a uniqueness statement for continuations on `ℂʳ` that are known to equal the series only
for `Re ν` sufficiently regular: such a continuation agrees with
the convergent series, and with the convergent intertwining integral, on the whole region of
convergence. The chamber `kpEisensteinConvergenceSet l` is the region of convergence for the flat
family `ω|·|^ν` with `l + Re ν` dominant.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
