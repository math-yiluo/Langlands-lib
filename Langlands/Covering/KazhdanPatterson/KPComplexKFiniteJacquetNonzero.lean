import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetOpenCellBridge
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationReduction
import Langlands.Global.RankinSelberg.ComplexJacquetNonzero

/-! # Nonvanishing of the continued Jacquet integral on compact-finite families -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open Langlands.Global.RankinSelbergGlobal
open ComplexCompactProfileFamily (characterList compactRestriction compactRestriction_isCompactProfile)
open ComplexGodementJacquetComparison (openCellIntegral)
open ComplexJacquetUnipotentMeasure (entryHaar)
open ComplexJacquetContinuation

attribute [local instance] ArchimedeanLocal.archimedeanComplexNMeasurable
  ArchimedeanLocal.archimedeanComplexNBorel

variable {r : ℕ}

/-- The flat family with the compact profile of a given standard vector. -/
def kpComplexProfileFlatFamily (k : Fin (r + 1) → ℤ) (s : Fin (r + 1) → ℂ)
    (f : Automorphic.complexStandardKFinite (r + 1) (characterList k s))
    (t : Fin (r + 1) → ℂ) : GeneralLinear (r + 1) ℂ → ℂ :=
  (transferProfile k s t f).val

theorem isKPComplexKFiniteFlatFamily_profile (k : Fin (r + 1) → ℤ) (s : Fin (r + 1) → ℂ)
    (f : Automorphic.complexStandardKFinite (r + 1) (characterList k s)) :
    IsKPComplexKFiniteFlatFamily k (kpComplexProfileFlatFamily k s f) := by
  have hm (t : Fin (r + 1) → ℂ) : kpComplexProfileFlatFamily k s f t ∈
      kFiniteFunctions (principalSeries ℂ (r + 1) (kpComplexCharacterFamily k t))
        (unitaryCompact ℂ (r + 1)) := by
    rw [kFiniteFunctions_kpComplexCharacterFamily]
    exact (transferProfile k s t f).property
  refine ⟨⟨fun t => (Submodule.mem_inf.mp (hm t)).1, fun t t' x hx => ?_⟩, hm⟩
  exact (transferProfile_apply_unitary k s t f ⟨x, hx⟩).trans
    (transferProfile_apply_unitary k s t' f ⟨x, hx⟩).symm

/-- With arbitrary additive scale and entry Haar measure, one compact-finite family
has nonzero continued open-cell integral at the prescribed point. -/
theorem exists_kpComplexKFiniteFlatFamily_openCellIntegral_ne_zero
    (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (k : Fin (r + 1) → ℤ) (s₀ : Fin (r + 1) → ℂ) :
    ∃ (F : (Fin (r + 1) → ℂ) → GeneralLinear (r + 1) ℂ → ℂ) (C : (Fin (r + 1) → ℂ) → ℂ),
      IsKPComplexKFiniteFlatFamily k F ∧ Differentiable ℂ C ∧
      (∀ t ∈ kpComplexDominantRegion (r + 1), C t = openCellIntegral a (entryHaar μ (r + 1)) (F t) 1) ∧
      C s₀ ≠ 0 ∧ F s₀ ≠ 0 := by
  obtain ⟨f, hf⟩ := complexJacquetNonzero r μ a k s₀
  have hC := canonicalJacquetFamily_properties μ a k (compactRestriction f.val)
    (compactRestriction_isCompactProfile f.property)
  refine ⟨kpComplexProfileFlatFamily k s₀ f, fun t => continuedJacquetFamilies μ a k s₀ f t 1,
    isKPComplexKFiniteFlatFamily_profile k s₀ f, hC.2.1 1, fun t ht => ?_, hf, ?_⟩
  · exact hC.2.2.2 t ((mem_kpComplexDominantRegion_iff_chamber t).mp ht) 1
  · unfold kpComplexProfileFlatFamily
    rw [transferProfile_self]
    intro h
    have he : f = 0 := Subtype.ext h
    rw [he, map_zero] at hf
    exact hf rfl

/-- Nonvanishing at any parameter refers to the entire continuation. -/
theorem exists_kpComplexKFiniteFlatFamily_continuation_ne_zero (k : Fin r → ℤ) (s : Fin r → ℂ) :
    ∃ (F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ) (C : (Fin r → ℂ) → ℂ),
      IsKPComplexKFiniteFlatFamily k F ∧ Differentiable ℂ C ∧
      (∀ t ∈ kpComplexDominantRegion r, C t = kpComplexCoordinateJacquetIntegral (F t)) ∧
      C s ≠ 0 := by
  cases r with
  | zero =>
    obtain ⟨F, hF, hd, hn⟩ := exists_isKPComplexFlatFamily_jacquetIntegral_ne_zero k s
    refine ⟨F, fun t => kpComplexCoordinateJacquetIntegral (F t), ⟨hF, fun t => ?_⟩,
      hd, fun _ _ => rfl, hn⟩
    have : Subsingleton (GeneralLinear 0 ℂ) :=
      ⟨fun x y => Units.ext (Subsingleton.elim _ _)⟩
    exact Submodule.mem_inf.mpr ⟨hF.1 t, (mem_kFiniteVectors_iff _ _ _).mpr (by infer_instance)⟩
  | succ m =>
    obtain ⟨F, C, hF, hd, he, hn, -⟩ :=
      exists_kpComplexKFiniteFlatFamily_openCellIntegral_ne_zero complexStandardMeasure (-1) k s
    exact ⟨F, C, hF, hd, fun t ht => (he t ht).trans
      (kpComplexCoordinateJacquetIntegral_eq_openCellIntegral (F t)).symm, hn⟩

/-- In the open chamber the coordinate integral itself is nonzero for some such family. -/
theorem exists_kpComplexKFiniteFlatFamily_jacquetIntegral_ne_zero (k : Fin r → ℤ) (s : Fin r → ℂ)
    (hs : s ∈ kpComplexDominantRegion r) :
    ∃ F, IsKPComplexKFiniteFlatFamily k F ∧ kpComplexCoordinateJacquetIntegral (F s) ≠ 0 := by
  obtain ⟨F, C, hF, -, he, hn⟩ := exists_kpComplexKFiniteFlatFamily_continuation_ne_zero k s
  exact ⟨F, hF, (he s hs) ▸ hn⟩

end Langlands.KazhdanPatterson
