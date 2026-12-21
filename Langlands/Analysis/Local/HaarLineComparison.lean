import Langlands.Analysis.Local.HaarLine
import Langlands.HarmonicAnalysis.HaarLine.Basic

/-! # Haar coordinates and integration functionals -/

noncomputable section
namespace Langlands.HaarLine

open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct CompactlySupported

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]

/-- Express compatible coordinate families as Haar integration functionals. -/
def realization (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] :
    Mes G ≃ₗ[ℂ] HarmonicAnalysis.HaarLine.Mes G :=
  (coord (haar : Measure G)).trans (HarmonicAnalysis.HaarLine.coord G haar).symm

/-- Transport of distributions along the realization, contragredient on the Haar line. -/
def realizeDist (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    (D : Type w) [AddCommGroup D] [Module ℂ D] :
    D ⊗[ℂ] DualMes G ≃ₗ[ℂ] D ⊗[ℂ] HarmonicAnalysis.HaarLine.Dual G :=
  TensorProduct.congr (LinearEquiv.refl ℂ D) (realization G).symm.dualMap

/-- Transport of tests along the realization. -/
def realizeTest (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    (V : Type v) [AddCommGroup V] [Module ℂ V] :
    V ⊗[ℂ] Mes G ≃ₗ[ℂ] V ⊗[ℂ] HarmonicAnalysis.HaarLine.Mes G :=
  TensorProduct.congr (LinearEquiv.refl ℂ V) (realization G)

variable (μ : Measure G) [μ.IsHaarMeasure]

theorem realization_vector : realization G (vector μ) = HarmonicAnalysis.HaarLine.vec G μ := by
  apply (HarmonicAnalysis.HaarLine.coord G haar).injective
  rw [realization, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    HarmonicAnalysis.HaarLine.coord_vec]
  rfl

theorem realization_coord (x : Mes G) :
    HarmonicAnalysis.HaarLine.coord G μ (realization G x) = coord μ x := by
  conv_lhs => rw [← expand μ x, map_smul, realization_vector]
  exact HarmonicAnalysis.HaarLine.coord_smul_vec G μ _

theorem realization_dualCoord (φ : DualMes G) :
    HarmonicAnalysis.HaarLine.dualCoord G μ ((realization G).symm.dualMap φ) = dualCoord μ φ := by
  rw [HarmonicAnalysis.HaarLine.dualCoord_apply, LinearEquiv.dualMap_apply,
    ← realization_vector, LinearEquiv.symm_apply_apply]
  rfl

/-- Any normalization gives the same realization. -/
theorem realization_eq :
    realization G = (coord μ).trans (HarmonicAnalysis.HaarLine.coord G μ).symm := by
  apply LinearEquiv.ext
  intro x
  apply (HarmonicAnalysis.HaarLine.coord G μ).injective
  rw [realization_coord, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {D : Type w} [AddCommGroup D] [Module ℂ D]

theorem realizeTest_coord (t : V ⊗[ℂ] Mes G) :
    HarmonicAnalysis.HaarLine.testCoord G V μ (realizeTest G V t) = testCoord μ V t := by
  induction t using TensorProduct.inductionOn with
  | tmul f x =>
    rw [realizeTest, TensorProduct.congr_tmul, HarmonicAnalysis.HaarLine.testCoord_tmul,
      realization_coord]
    rfl
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]

theorem realizeDist_coord (d : D ⊗[ℂ] DualMes G) :
    HarmonicAnalysis.HaarLine.distCoord G D μ (realizeDist G D d) = distCoord μ D d := by
  induction d using TensorProduct.inductionOn with
  | tmul d φ =>
    rw [realizeDist, TensorProduct.congr_tmul, HarmonicAnalysis.HaarLine.distCoord_tmul,
      LinearEquiv.dualMap_apply, ← realization_vector, LinearEquiv.symm_apply_apply]
    rfl
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]

theorem realizeTest_integrate (t : C_c(G, ℂ) ⊗[ℂ] Mes G) :
    HarmonicAnalysis.HaarLine.integrate G (realizeTest G C_c(G, ℂ) t) =
      ∫ g, testCoord μ C_c(G, ℂ) t g ∂μ := by
  rw [HarmonicAnalysis.HaarLine.integrate_eq G μ, realizeTest_coord]

theorem realization_pairing (L : D →ₗ[ℂ] Module.Dual ℂ V) (d : D ⊗[ℂ] DualMes G)
    (t : V ⊗[ℂ] Mes G) :
    HarmonicAnalysis.HaarLine.pairing G L (realizeDist G D d) (realizeTest G V t) =
      pairing μ L d t := by
  rw [HarmonicAnalysis.HaarLine.pairing_eq_coord G L μ, realizeTest_coord, realizeDist_coord]
  rfl

end Langlands.HaarLine
