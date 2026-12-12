import Langlands.Covering.KazhdanPatterson.KPAdelePlaceHaarSplitting
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexWeights

/-! # Complex flat sections for the Gauss sum comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField KTheory _root_.MeasureTheory
open Langlands.Global (Adeles)
open Langlands.Covering.GenuineAutomorphic
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "P" => Fin 2 → ℂ
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "ec[" p "]" => InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (IsTotallyComplex.isComplex p)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)

/-- The negative Whittaker phase from the restriction of `ψ` to the complex
place `p`, scaled by `a` in the complex coordinate. -/
noncomputable def gaussAdelicComplexPhase
    (p : InfinitePlace K) (ψ : AddChar (Adeles K) Circle) (a : ℂˣ) : ℂ → ℂ :=
  kpRankTwoGaussComplexPhase ec[p] (ψ.compAddMonoidHom (kpAdeleSingle (.inr p))) a

/-- Every continuous inducing character on the arithmetic cover determines a complex flat
family at each place with entire Jacquet integral for the scaled phase and with nonzero
Jacquet value at the inducing parameter. -/
theorem exists_gaussComplexFlatFamily (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hω : letI := C.localTopology; letI := (D).adelicTopology; Continuous ω)
    (p : InfinitePlace K) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ) (a : ℂˣ) :
    ∃ (k : Fin 2 → ℤ) (e : P) (F : P → G → ℂ),
      (∀ d : Fin 2 → ℂˣ, (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i)) ∧
      IsKPComplexFlatFamily k F ∧ (∀ s, F s ≠ 0) ∧
      (let phase := gaussAdelicComplexPhase p ψ a
       Differentiable ℂ (fun ν : P => kpRankTwoGaussComplexJacquetIntegral μ phase (F (e + ν))) ∧
       kpRankTwoGaussComplexJacquetIntegral μ phase (F e) ≠ 0) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  have hA (b : rootsOfUnity n K) : b ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property)
  let U := kpNumberFieldUnipotentLiftFamily D C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection C.rationalLift hA C.projection_rationalLift
  have hs : Continuous (C.gaussComplexAdelicPlaceLift p) :=
    ((D).continuous_localEmbedding C.isOpen_liftedLevel (.inr p)).comp
      (C.isKPComplexPlaceSplitting_gaussComplexSplitting p).1
  obtain ⟨k, e, hdiag, _⟩ :=
    kpComplexPlaceFlatRestriction D 0 (IsTotallyComplex.isComplex p) U ω
      hA hω (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p) hs
  let ψp := ψ.compAddMonoidHom (kpAdeleSingle (.inr p))
  let phase := gaussAdelicComplexPhase p ψ a
  let e₀ := InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
  have hec : Continuous ec[p].symm := e₀.symm.continuous
  have hψp : Continuous (ψp : p.Completion → Circle) := hψ.comp (continuous_kpAdeleSingle (.inr p))
  have hphase : Continuous phase :=
    continuous_kpRankTwoGaussComplexPhase ec[p] hec ψp hψp a
  have hphase₀ : phase 0 ≠ 0 := by
    rw [show phase 0 = 1 from kpRankTwoGaussComplexPhase_zero ec[p] ψp a]
    exact one_ne_zero
  obtain ⟨F, hF, hne, _, hd, hJ⟩ :=
    exists_kpRankTwoGaussComplexJacquetIntegral_ne_zero μ hphase hphase₀ k e
  exact ⟨k, e, F, hdiag, hF, hne, hd.comp (differentiable_id.const_add e), hJ⟩

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
