import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Analysis.Local.CompactQuotientDiscreteDecompositionProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCompactTrace

/-! # The discrete spectrum of the Harris rational quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open NumberField MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient (rationalSubgroup σ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)

local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "V" => Lp ℂ 2 ν

/-- Irreducible Hilbert summands of the right action on the rational quotient, with
finiteness of each equivalence class. -/
structure QuotientSpectrum where
  summands : Set (Submodule ℂ V)
  nonzero (P : summands) : P.val ≠ ⊥
  closed (P : summands) : IsClosed (P.val : Set V)
  invariant (P : summands) (g : H) (x : V) : x ∈ P.val → π g x ∈ P.val
  irreducible (P : summands) (W : Submodule ℂ V) : W ≤ P.val → IsClosed (W : Set V) →
    (∀ g : H, ∀ x ∈ W, π g x ∈ W) → W = ⊥ ∨ W = P.val
  hilbertSum : IsHilbertSum ℂ (fun P : summands => (P.val : Submodule ℂ V))
    (fun P => P.val.subtypeₗᵢ)
  finiteMultiplicity (P : summands) :
    {W : Submodule ℂ V | W ∈ summands ∧ ∃ U : P.val ≃ₗᵢ[ℂ] W,
      ∀ (g : H) (x : P.val), (U ⟨π g x, invariant P g x x.2⟩ : V) = π g (U x)}.Finite

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [CompactSpace (LeftQuotient (rationalSubgroup σ))] [μH.IsHaarMeasure]

private theorem nonempty_quotientSpectrum : Nonempty (QuotientSpectrum σ μH ν hν) := by
  have hclosed : IsClosed (Λ : Set H) := Subgroup.isClosed_of_discreteTopology
  let : T2Space Q := leftQuotient_t2Space Λ hclosed
  let : ν.Regular := hν.regular
  let : Countable Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Λ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have hinner (g : H) (x y : V) : inner ℂ (π g x) (π g y) = inner ℂ x y :=
    (LinearMap.norm_map_iff_inner_map_map (π g).toLinearMap).mp
      (norm_quotientRightRegular_apply Λ ν hν.right_invariant g) x y
  obtain ⟨S, hS, hsum, hmult⟩ :=
    compactQuotientDiscreteDecomposition Λ hclosed Measure.count μH ν hν inferInstance π hinner
      (continuous_quotientRightRegular_apply Λ ν hν.right_invariant)
      (quotientRightRegular_coeFn Λ ν hν.right_invariant)
  exact ⟨⟨S, fun P => (hS P.val P.prop).1, fun P => (hS P.val P.prop).2.1,
    fun P => (hS P.val P.prop).2.2.1, fun P => (hS P.val P.prop).2.2.2, hsum,
    fun P => hmult P.val P.prop ((hS P.val P.prop).2.2.1)⟩⟩

/-- The Hilbert decomposition at the specified compatible quotient measure. -/
def kottwitzQuotientSpectrum : QuotientSpectrum σ μH ν hν :=
  Classical.choice (nonempty_quotientSpectrum σ μH ν hν)

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.KottwitzGlobal.QuotientSpectrum

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] {σ : AlgebraInvolution ℚ A}
  {μH : Measure (QuotientPoints σ)} {ν : Measure (LeftQuotient (rationalSubgroup σ))}
  {hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν}

variable (S : QuotientSpectrum σ μH ν hν)

/-- Compression of a bounded operator to an irreducible summand of the quotient action. -/
def compress (P : S.summands) (B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : P.val →L[ℂ] P.val := by
  let : CompleteSpace P.val := (S.closed P).completeSpace_coe
  exact P.val.orthogonalProjectionOnto ∘L B ∘L P.val.subtypeL

/-- The operator trace of the compression to a summand. -/
def traceCompression (P : S.summands) (B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : ℂ :=
  let : CompleteSpace P.val := (S.closed P).completeSpace_coe
  operatorTrace (S.compress P B)

theorem trace_hasSum (B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hB : IsTraceClass B) :
    Summable (fun P : S.summands => ‖S.traceCompression P B‖) ∧
      HasSum (fun P : S.summands => S.traceCompression P B) (operatorTrace B) := by
  let (P : S.summands) : CompleteSpace P.val := (S.closed P).completeSpace_coe
  exact hilbertSum_trace_hasSum (fun P : S.summands => P.val) S.hilbertSum B hB

end Langlands.Shimura.KottwitzGlobal.QuotientSpectrum

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzReal KottwitzGlobal Langlands.GroupScheme

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution

variable [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (μH : Measure (QuotientPoints D.rationalInvolution)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)

/-- The compatible geometric sum equals the absolutely convergent sum of traces on
the irreducible Hilbert summands of the quotient action for the compact test. -/
theorem geometricValue_hasSum_kottwitzSpectrum (hG : IsConnectedReductive D.rationalGroupScheme)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    {R : Type*} [CommRing R] (emb : R →+* ℂ) (J : OpenSubgroup Gf)
    (hJ : IsCompact (J : Set Gf)) (w : Gf ⧸ J.toSubgroup →₀ R)
    (Γ : GeometricSide σ μH fInf.toFun (fun y => emb (w y))) :
    let S := kottwitzQuotientSpectrum σ μH ν hν
    let B := quotientIntegratedAction σ μH ν hν
      (compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w)
    Summable (fun P : S.summands => ‖S.traceCompression P B‖) ∧
      HasSum (fun P : S.summands => S.traceCompression P B) Γ.value := by
  intro S B
  rw [D.geometricValue_eq_compactQuotientTrace μH ν hν hG fInf emb J hJ w Γ]
  exact S.trace_hasSum B (D.isTraceClass_compactQuotientTest μH ν hν hG fInf emb J hJ w)

end Langlands.Shimura.CentralSimpleUnitaryData
