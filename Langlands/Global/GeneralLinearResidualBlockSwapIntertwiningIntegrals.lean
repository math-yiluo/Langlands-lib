import Langlands.Global.GeneralLinearResidualBlockSwapNormalizedFactorization

/-! # Archimedean intertwining integrals of the block swap for arbitrary Haar measures

Rescaling the Haar measure on the field by `κ` rescales a convergent standard intertwining integral
by `κ ^ #inv`, one factor per inversion coordinate (`IsIntertwiningIntegral.smul_measure`). For
the interchange of the two blocks at the infinite places this turns the unnormalized presentations
`P₀ i` (for the self-dual measures) into explicit intertwining integrals
`archimedeanBlockSwapIntertwiningOperator P₀ κ i s` for the measures `μ i = κ i • μ_{ψ_{a i}}` on
a right half-plane `Re s > c`. See the paired Markdown. -/

noncomputable section

universe u

open scoped NNReal

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open MeasureTheory Langlands.GeneralLinear Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} {B : BlockShape N}

/-- If `A₀` is the standard intertwining integral at `s` for the Haar measure `μ₀` and
`μ = κ • μ₀`, then `κ ^ #inv(σ) • A₀` is the standard intertwining integral at `s` for `μ`. -/
theorem IsIntertwiningIntegral.smul_measure {μ μ₀ : AdditiveHaarMeasure F} {κ : ℝ≥0}
    (hκ : μ.measure = κ • μ₀.measure) {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    {s : Fin B.length → ℂ} {A₀ : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA₀ : IsIntertwiningIntegral μ₀ σ π s A₀) :
    IsIntertwiningIntegral μ σ π s
      ((((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates B σ)) • A₀) := by
  have : ProperSpace F := FiniteDimensional.proper_rclike F F
  have hscale : (Measure.pi fun _ : InversionCoordinates B σ => μ.measure) =
      κ ^ Fintype.card (InversionCoordinates B σ) •
        (Measure.pi fun _ : InversionCoordinates B σ => μ₀.measure) := by
    simp only [hκ, pi_nnreal_smul, Finset.prod_const, Finset.card_univ]
  intro f g
  obtain ⟨hi, he⟩ := hA₀ f g
  rw [hscale]
  refine ⟨hi.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, he, NNReal.smul_def, Complex.real_smul]
  change _ = (((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates B σ)) * (A₀.val f).val g
  simp only [NNReal.coe_pow, Complex.ofReal_pow]

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.CuspidalPairEisenstein

open scoped Classical

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual ArchimedeanSection
open Langlands.GeneralLinear Langlands.HarmonicAnalysis

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}

/-- The **archimedean block-swap intertwining operators** attached to meromorphic families
`P₀ i` of unnormalized operators of the interchange of the two blocks of `π i` and to
nonnegative reals `κ i`: `κ i ^ #inv` times the value of `P₀ i` at `placeParameter r t s`.
When `P₀ i` presents the unnormalized operator for the Haar measure `μ₀` and `μ i = κ i • μ₀`,
this is the convergent intertwining integral for `μ i` once `Re s` is large
(`exists_isIntertwiningIntegral_archimedeanBlockSwapIntertwiningOperator`). -/
def archimedeanBlockSwapIntertwiningOperator
    (P₀ : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks))
    (κ : Index F → ℝ≥0) (i : Index F) (s : ℂ) :
    InducedMap (B := blockShape r t)
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (placeParameter r t s)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
        (placeParameter r t s)) :=
  (((κ i : ℝ) : ℂ) ^ Fintype.card
      (NormalizedIntertwining.InversionCoordinates (blockShape r t) LocalJacquet.swapBlocks)) •
    (P₀ i).value (placeParameter r t s)

/-- **Existence of the archimedean intertwining integrals of the block swap.** If `P₀ i` is the
unnormalized presentation in a normalized presentation with witnesses for `Sys i`, `a i`, and
`μ i = κ i • μ_{ψ_{a i}}`, then on a right half-plane `Re s > c` the operators
`archimedeanBlockSwapIntertwiningOperator P₀ κ i s` are the intertwining integrals at
`placeParameter r t s` for the measures `μ i`. -/
theorem exists_isIntertwiningIntegral_archimedeanBlockSwapIntertwiningOperator
    (Sys : ∀ i : Index F, ParameterSystem (placeField i)) (a : ∀ i : Index F, (placeField i)ˣ)
    {ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param}
    {P₀ P : ∀ i, MeromorphicFamily
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i)) id
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks)}
    (hP : ∀ i, IsNormalizedPresentationWith (Sys i) (a i) (B := blockShape r t)
      LocalJacquet.swapBlocks (π i) (ds i) (P₀ i) (P i))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) (κ : Index F → ℝ≥0)
    (hκ : ∀ i, (μ i).measure = κ i • ((Sys i).selfDualMeasure (a i)).measure) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → ∀ i,
      IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
        LocalJacquet.swapBlocks (π i) (placeParameter r t s)
        (archimedeanBlockSwapIntertwiningOperator P₀ κ i s) := by
  have hc := fun i => (hP i).2.1
  choose c hc using hc
  refine ⟨∑ i, |c i|, fun s hs i => ?_⟩
  have hci : c i < s.re := BlockSwapCleared.lt_of_sum_abs_lt c i hs
  have hinv : ∀ ij ∈ permutationInversions (blockShape r t).length LocalJacquet.swapBlocks,
      c i < (placeParameter r t s ij.1 - placeParameter r t s ij.2).re := by
    intro ij hij
    rw [eq_of_mem_permutationInversions_swapBlocks hij, placeParameter_sub]
    exact hci
  exact ((hc i _ hinv).2).smul_measure (hκ i)

end Langlands.Global.CuspidalPairEisenstein
