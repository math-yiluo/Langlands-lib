import Langlands.BaseChange.CyclicExternalTensorTrace
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.DivisionTraceIndependence
import Langlands.JacquetLanglands.DivisionWeylMeasure
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.Representation.Hecke.NormalizedIndicator

/-! # A regular split-division test with nonzero twisted trace -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open MeasureTheory
open scoped TensorProduct

universe u v

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

variable [IsTopologicalGroup Dˣ] [T2Space Dˣ] [LocallyCompactSpace Dˣ]
  [TotallyDisconnectedSpace Dˣ] [SecondCountableTopology Dˣ]

local instance : MeasurableSpace Dˣ := borel _
local instance : BorelSpace Dˣ := ⟨rfl⟩

variable (μ : Measure Dˣ) [μ.IsHaarMeasure]
  {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Dˣ V)
  (hρ : IsAdmissible ρ)

/-- Two factors at a split division place whose convolution has regular
support and nonzero character on the specified representation. -/
structure SplitDivisionExceptionalTests where
  factors : Fin 2 → SchwartzBruhat Dˣ
  productRegularSupport : ∀ x y, factors 0 x * factors 1 y ≠ 0 → IsRegular F D (x * y)
  regularSupport : Function.support (convolutionProduct μ factors : Dˣ → ℂ) ⊆
    {g | IsRegular F D g}
  character_ne_zero : Character.distribution μ ρ hρ (convolutionProduct μ factors) ≠ 0

omit [SecondCountableTopology Dˣ] in
/-- Pick a regular point inside the open kernel of the division representation
and test in a compact open neighbourhood of that point. A normalized right
local unit yields the second split factor. -/
theorem splitDivisionExceptionalTests_nonempty (hirr : ρ.IsIrreducible) :
    Nonempty (SplitDivisionExceptionalTests F D μ ρ hρ) := by
  classical
  let : FiniteDimensional ℂ V := irreducibleDivisionUnitsFiniteDimensional F D ρ hρ.1 hirr
  let : Nontrivial V := by
    let := hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) ρ.asModule
  have ho : IsOpen {g : Dˣ | ρ g = 1} := isOpen_setOf_eq_one ρ hρ.1
  obtain ⟨g, hg, hreg⟩ := exists_isRegular_mem F D ho (show ρ 1 = 1 from map_one ρ)
  obtain ⟨U, hU, hgU, hval⟩ := hasCharacterValue_trace ρ hρ g μ
  obtain ⟨W, hWc, hWo, hgW, hW⟩ := exists_isCompact_isClopen_subset
    (hU.inter (isOpen_regularDivision F D)) ⟨hgU, hreg⟩
  let f := Hecke.TestFunction.characteristic hWo hWc
  have hfs : Function.support (f : Dˣ → ℂ) = W :=
    Hecke.TestFunction.support_characteristic hWo hWc
  have hsub : Function.support (f : Dˣ → ℂ) ⊆ U := by
    rw [hfs]
    exact hW.trans Set.inter_subset_left
  have htrace := hval f hsub
  have hmass : ∫ y, f y ∂μ = ((μ W).toReal : ℂ) := by
    change ∫ y, W.indicator (fun _ => (1 : ℂ)) y ∂μ = _
    rw [integral_indicator_const _ hWo.isClosed.measurableSet, Measure.real]
    simp
  have hm : ((μ W).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
      (hWo.isOpen.measure_pos μ ⟨g, hgW⟩).ne' hWc.measure_lt_top.ne).ne'
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos : 0 < Module.finrank ℂ V).ne'
  have hf : Character.distribution μ ρ hρ f ≠ 0 := by
    rw [htrace, hmass, (show ρ g = 1 from hg), LinearMap.trace_one]
    exact mul_ne_zero hdim hm
  obtain ⟨K, _, hKc, hK⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance Dˣ {f} ⊤
  let e := Hecke.HeckeAlgebra.normalizedIndicator μ K hKc
  let ψ : Fin 2 → SchwartzBruhat Dˣ := Fin.cases f (fun _ => Hecke.HeckeAlgebra.toTestFunction μ e)
  have hconv : convolutionProduct μ ψ = f := by
    rw [convolutionProduct_succ, convolutionProduct_zero]
    exact Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μ K hKc
      ((Hecke.HeckeAlgebra.toTestFunction μ).symm f) (hK f (Finset.mem_singleton_self f)).2
  refine ⟨⟨ψ, ?_, ?_, ?_⟩⟩
  · intro x y hxy
    change f x * e y ≠ 0 at hxy
    have hy : y ∈ K := by
      by_contra hyn
      exact hxy (by simp [e, Hecke.HeckeAlgebra.normalizedIndicator_apply,
        Set.indicator_of_notMem hyn])
    have hxy' : x * y ∈ Function.support (f : Dˣ → ℂ) := by
      change f (x * y) ≠ 0
      rw [(hK f (Finset.mem_singleton_self f)).2 ⟨y, hy⟩ x]
      exact left_ne_zero_of_mul hxy
    rw [hfs] at hxy'
    exact (hW hxy').2
  · rw [hconv, hfs]
    exact hW.trans Set.inter_subset_right
  · rw [hconv]
    exact hf

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsModuleTopology F D] in
/-- The exchange intertwiner on the two copies of the division representation
has nonzero twisted trace against the constructed tensor test. -/
theorem SplitDivisionExceptionalTests.twistedDistribution_ne_zero
    (test : SplitDivisionExceptionalTests F D μ ρ hρ) :
    let π := FiniteTensor.external (fun _ : Fin 2 => ρ)
    let hπ := FiniteTensor.isAdmissible_external (fun _ : Fin 2 => ρ) (fun _ => hρ)
    let S := PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm
    twistedDistribution (Measure.pi fun _ : Fin 2 => μ) π hπ S.toLinearMap
      (SchwartzBruhat.piTensor test.factors) ≠ 0 := by
  intro π hπ S
  have h : twistedDistribution (Measure.pi fun _ : Fin 2 => μ) π hπ S.toLinearMap
      (SchwartzBruhat.piTensor test.factors) =
      Character.distribution μ ρ hρ (convolutionProduct μ test.factors) :=
    cyclicExternalTensorTrace Dˣ μ V ρ hρ 1 test.factors
  rw [h]
  exact test.character_ne_zero

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsModuleTopology F D] [SecondCountableTopology Dˣ] in
/-- The orbit function of the matching ordinary test vanishes at every
nonregular element of the division group. -/
theorem SplitDivisionExceptionalTests.conjugate_apply_eq_zero_of_not_regular
    (test : SplitDivisionExceptionalTests F D μ ρ hρ) {g : Dˣ}
    (hg : ¬ IsRegular F D g) (x : Dˣ) :
    convolutionProduct μ test.factors (x⁻¹ * g * x) = 0 := by
  by_contra h
  have hr := test.regularSupport h
  have h' := (show IsRegular F D (x⁻¹ * g * x) from hr).conjugate x⁻¹
  apply hg
  simpa [mul_assoc] using h'

end Langlands.Shimura.HarrisClozel
