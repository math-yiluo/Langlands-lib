import Langlands.Representation.NormalizedIntertwining.Archimedean.FlatNormalizedComparison
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationWith
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointOpenCell
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-! # The open-cell form of the two-block intertwining integral and normalized operators -/

noncomputable section

open scoped NNReal

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis MeasureTheory
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks swapSigns)

variable {K : Type} [RCLike K] {N : ℕ} {B : BlockShape N}

/-- The compact picture of the left translate of `f` by a unitary block scalar `a` is the
compact picture of `f` read at `a k`. -/
theorem compactRestriction_translateByBlockScalar {π : Blocks K B} {s : Fin B.length → ℂ}
    (a : Fin B.length → Kˣ) (ha : ∀ b, ‖(a b : K)‖ = 1) (f : inducedKFinite π s) :
    compactRestriction (translateByBlockScalar a f) = fun k : unitaryCompact K N =>
      compactRestriction f ⟨B.blockScalar K a * (k : Langlands.GeneralLinear N K),
        mul_mem (blockScalar_mem_unitaryCompact a ha) k.2⟩ :=
  funext fun k => slice_mul_left_blockScalar s a (f : Langlands.GeneralLinear N K → ℂ) k

/-- Left translation by a unitary block scalar preserves equality of compact pictures, also
between different parameters. In particular it maps flat families to flat families. -/
theorem compactRestriction_translateByBlockScalar_congr {π : Blocks K B}
    {s s' : Fin B.length → ℂ} (a : Fin B.length → Kˣ) (ha : ∀ b, ‖(a b : K)‖ = 1)
    {f : inducedKFinite π s} {f' : inducedKFinite π s'}
    (h : compactRestriction f = compactRestriction f') :
    compactRestriction (translateByBlockScalar a f) =
      compactRestriction (translateByBlockScalar a f') := by
  rw [compactRestriction_translateByBlockScalar a ha f,
    compactRestriction_translateByBlockScalar a ha f', h]

variable {r t : ℕ}

/-- The **open-cell numerator** of a meromorphic presentation `P` of the operators for the
interchange of the two blocks of `blockShape r t`: the numerator `P.num s` composed with left
translation by the sign block scalar `swapSigns K t`, as in the open-cell form
`openCellIntertwining`. -/
def openCellNumerator {π : Blocks K (blockShape r t)}
    (P : MeromorphicFamily (B' := permutedShape (blockShape r t) swapBlocks) π
      (permutedBlocks (B := blockShape r t) swapBlocks π) id
      (permutedParameter (B := blockShape r t) swapBlocks))
    (s : Fin (blockShape r t).length → ℂ) :
    inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks (B := blockShape r t) swapBlocks π)
      (permutedParameter (B := blockShape r t) swapBlocks s) :=
  (P.num s).val ∘ₗ blockScalarTranslation (swapSigns K t)

variable [MeasurableSpace K] [BorelSpace K]

/-- **Open-cell form against the normalized operator.** Let `P₀`, `P` be presentations of the
unnormalized and normalized operators for the interchange of the two blocks of
`blockShape r t`, with witnesses `ds` for the parameter system `S` and the additive character
`ψ_a`. For every Haar measure `μ` there are `c₀` and `κ > 0`, with `μ` equal to `κ` times the
self-dual measure of `ψ_a`, such that, whenever
`c₀ < Re (s 0 - s 1)`, every intertwining integral `A` for `μ` at `s` satisfies, on every
`f`,

`(L-denominator(s) · P.den s) • (open-cell form of A) f =
  (κ ^ #inversion coordinates · L-numerator(s)) • openCellNumerator P s f`. -/
theorem exists_openCellIntertwining_eq_num (S : ParameterSystem K) (a : Kˣ)
    {π : Blocks K (blockShape r t)} {ds : Fin (blockShape r t).length → List S.Param}
    {P₀ P : MeromorphicFamily (B' := permutedShape (blockShape r t) swapBlocks) π
      (permutedBlocks (B := blockShape r t) swapBlocks π) id
      (permutedParameter (B := blockShape r t) swapBlocks)}
    (h : IsNormalizedPresentationWith S a (B := blockShape r t) swapBlocks π ds P₀ P)
    (μ : AdditiveHaarMeasure K) :
    ∃ (c₀ : ℝ) (κ : ℝ≥0), 0 < κ ∧ μ.measure = κ • (S.selfDualMeasure a).measure ∧
      ∀ s : Fin (blockShape r t).length → ℂ, c₀ < (s (0 : Fin 2) - s (1 : Fin 2)).re →
        ∀ A : InducedMap (B := blockShape r t) (B' := permutedShape (blockShape r t) swapBlocks)
            π s (permutedBlocks (B := blockShape r t) swapBlocks π)
            (permutedParameter (B := blockShape r t) swapBlocks s),
          IsIntertwiningIntegral (B := blockShape r t) μ swapBlocks π s A →
          ∀ f : inducedKFinite π s,
            (normalizingDenominator S swapBlocks ds a s * P.den s) • openCellIntertwining A f =
              (((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates (blockShape r t) swapBlocks) *
                  normalizingNumerator S swapBlocks ds s) • openCellNumerator P s f := by
  have hex := (flatNormalizedComparison S (r + t + 2) (blockShape r t) a swapBlocks π ds P₀ P
    h.1 h.2.1 h.2.2).1
  obtain ⟨c₀, hμ⟩ := hex
  obtain ⟨κ, hκ, hμκ, hA⟩ := hμ μ
  refine ⟨c₀, κ, hκ, hμκ, fun s hs A hAi f => ?_⟩
  have hinv : ∀ ij ∈ permutationInversions (blockShape r t).length swapBlocks,
      c₀ < (s ij.1 - s ij.2).re := by
    intro ij hij
    have hset : permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) =
        {((0 : Fin 2), (1 : Fin 2))} :=
      permutationInversions_swap_adjacent rfl
    have hij' : ij ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) := by
      rw [← hset]
      exact hij
    have h01 : ij = ((0 : Fin 2), (1 : Fin 2)) := Finset.mem_singleton.mp hij'
    rw [h01]
    exact hs
  have heq := congrArg (fun A' : InducedMap (B := blockShape r t)
      (B' := permutedShape (blockShape r t) swapBlocks) π s
      (permutedBlocks (B := blockShape r t) swapBlocks π)
      (permutedParameter (B := blockShape r t) swapBlocks s) => A'.val (blockScalarTranslation (swapSigns K t) f))
    (hA s hinv A hAi)
  exact heq

end Langlands.NormalizedIntertwining.Archimedean
