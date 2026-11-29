import Langlands.Representation.AffineGeneric.SelectionTest
import Langlands.BaseChange.SplitMatching
import Langlands.BaseChange.SplitTensorCuspForm
import Langlands.Representation.Hecke.NormalizedIndicator
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Matching cuspidal tests with an open set of nonzero elliptic orbital integrals -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.QuotientIntegration
open Langlands.JacquetLanglands Langlands.AffineGeneric Langlands.TraceFormula ValuativeRel
open Langlands.GeneralLinear

universe u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Convolution

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (J : OpenSubgroup G) (hJ : IsCompact (J : Set G))

local notation "e" => HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ J hJ)

private theorem convolutionProduct_normalizedIndicator (m : ℕ) :
    convolutionProduct μ (fun _ : Fin (m + 1) => e) = e := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [convolutionProduct_succ, show Fin.tail (fun _ : Fin (m + 2) => e) =
      (fun _ : Fin (m + 1) => e) from rfl, ih]
    exact HeckeAlgebra.normalizedIndicator_idempotent μ J hJ

/-- Padding a right-invariant test with normalized subgroup indicators leaves
its split convolution product equal to the original test. -/
theorem convolutionProduct_cons_normalizedIndicator (f : SchwartzBruhat G)
    (hf : ∀ k : J, ∀ x, f (x * (k : G)) = f x) (m : ℕ) :
    convolutionProduct μ (Fin.cons f (fun _ : Fin m => e)) = f := by
  cases m with
  | zero => simp only [convolutionProduct_zero, Fin.cons_zero]
  | succ m =>
    rw [convolutionProduct_succ, Fin.cons_zero, Fin.tail_cons, convolutionProduct_normalizedIndicator]
    exact HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μ J hJ f hf

end Convolution

/-- At a split place a tensor with a cuspidal coordinate has a cuspidal matching
convolution whose regular elliptic orbital integrals are nonzero on a nonempty
open set. The ordinary test equals one on that set. -/
def SplitCuspidalCalibrationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r m : ℕ),
    let G := GeneralLinear (r + 1) F
    let E := GeneralLinear (r + 1) (Fin (m + 1) → F)
    letI : MeasurableSpace G := borel _
    letI : MeasurableSpace E := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure],
      ∃ (ν : Measure E) (ψ : Fin (m + 1) → SchwartzBruhat G) (V : Set G),
        let f := convolutionProduct μ ψ
        let φ := splitTensor (fun j => (ψ j : G → ℂ))
        ν.IsHaarMeasure ∧ IsSplitProductHaar μ ν ∧
        AreConcordant (splitCyclicShift F (m + 1)) (m + 1) μ ν φ (f : G → ℂ) ∧
        φ ∈ schwartzBruhatSubmodule E ∧
        HasVanishingConstantTerms (ψ 0 : G → ℂ) ∧
        HasVanishingConstantTerms (f : G → ℂ) ∧
        IsOpen V ∧ V.Nonempty ∧
        ∀ γ ∈ V, IsRegularElliptic γ ∧ f γ = 1 ∧
          ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μγ νγ → orbitalIntegral γ νγ (f : G → ℂ) ≠ 0

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine-generic selection test supplies both the cusp condition and
elliptic orbital nonvanishing. Padding it with local units preserves the lower test. -/
theorem splitCuspidalCalibration : SplitCuspidalCalibrationStatement.{u} := by
  classical
  intro F _ _ _ _ _ r m G E μ _
  let : MeasurableSpace G := borel _
  let : MeasurableSpace E := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : BorelSpace E := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  let : Fintype (Residue F) := Fintype.ofFinite (Residue F)
  obtain ⟨χ, hχ⟩ := exists_addChar_ne_one (k := Residue F)
  obtain ⟨A, hA, hKl⟩ := exists_kloosterman_ne_zero χ hχ (r + 1)
  let f : SchwartzBruhat G := selectionTest ϖ χ A
  have hcusp : HasVanishingConstantTerms (f : G → ℂ) := hasVanishingConstantTerms_selectionTest hϖ hχ
  obtain ⟨J, _, hJ, hFix⟩ := TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  let ψ : Fin (m + 1) → SchwartzBruhat G :=
    Fin.cons f (fun _ => HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ J hJ))
  have hψ₀ : ψ 0 = f := Fin.cons_zero _ _
  have hConv : convolutionProduct μ ψ = f :=
    convolutionProduct_cons_normalizedIndicator μ J hJ f ((hFix f (by simp)).2) m
  obtain ⟨⟨ν, hν, hProduct⟩, hMatch⟩ := splitMatching F (r + 1) m μ
  let V : Set G := {γ | γ ∈ iwahoriRadical r ∧ coordProd ϖ γ = A}
  refine ⟨ν, ψ, V, hν, hProduct, hMatch ν hν hProduct ψ,
    (splitTensorCuspForm F (r + 1) (m + 1) ψ).1, ?_, ?_,
    isOpen_selectionSet ϖ A, selectionSet_nonempty hϖ A, ?_⟩
  · rwa [hψ₀]
  · rwa [hConv]
  · rintro γ ⟨hγ, hγA⟩
    have hD : coordProd ϖ γ ≠ 0 := hγA ▸ hA
    rw [hConv]
    refine ⟨isRegularElliptic_of_coordProd_ne_zero hϖ hγ hD,
      selectionTest_apply_of_mem ϖ χ A hKl hA hγ hγA, ?_⟩
    intro μγ _ _ νγ hCompat
    exact orbitalIntegral_selectionTest_ne_zero hϖ hKl hA hγ hγA μ μγ νγ hCompat

end Langlands.BaseChange
