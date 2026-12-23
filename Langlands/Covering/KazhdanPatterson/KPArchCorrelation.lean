import Langlands.Covering.KazhdanPatterson.KPSquareApproximation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSquareOperators
import Langlands.Covering.KazhdanPatterson.KPTransferredBlockComparisonStatement
import Langlands.TraceFormula.ArchimedeanCharacterKernels
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof

/-! # Positive approximation on smooth archimedean correlations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Analysis.OperatorIdeals
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "Test" => SmoothCompactKernel K (r+1)
local notation "m" => leftHaarMeasure K (r+1)
private local instance : MeasurableSpace G := ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace G := ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)

private theorem squareSystem_of_family {I : Type} {χ : I → Test → ℂ}
    (H : I → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (σ : ∀ i, G →* (H i →L[ℂ] H i))
    (Z : ∀ i, Test → (H i →L[ℂ] H i)) (hσ : ∀ i, IsIrreducibleUnitaryRepresentation (σ i))
    (hz : ∀ i g, IsIntegratedOperator m (σ i) g (Z i g)) (he : ∀ i g, operatorTrace (Z i g) = χ i g) :
    IsKPSquareSystem (fun i g => χ i (correlation m g)) := by
  let A (i : I) := integratedLinearMap m (hσ i).1 (hz i)
  have hcorr (i : I) (g : Test) : Z i (correlation m g) = (A i g).adjoint.comp (A i g) :=
    integrated_correlation m (hσ i).1 (hz i) g
  simp_rw [← he, hcorr]
  have hf : IsKPSquareOperatorFamily (T := Test) σ A := by
    refine ⟨fun i => (hσ i).1.2, fun i => (hσ i).2, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have := (hσ i).2.1
      obtain ⟨x,hx⟩ := exists_ne (0 : H i)
      obtain ⟨g,hg⟩ := exists_integrated_ne_zero m (hσ i).1 (hz i) hx
      change A i g x ≠ 0 at hg
      rw [hi] at hg
      exact hg rfl
    · intro y g
      exact ⟨leftTranslate y g, fun i => ContinuousLinearMap.ext
        (integrated_leftTranslate m (hσ i).1 (hz i) y g)⟩
    · intro i j B hB g
      exact ContinuousLinearMap.ext (map_integrated_apply m (hσ i).1 (hz i) (hz j) B hB g)
    · intro i g
      rw [← hcorr]
      obtain ⟨T,hT,ht⟩ := archimedeanUnitaryTraceClass K (r+1) m (H i) (σ i) (hσ i) (correlation m g)
      have heq : Z i (correlation m g) = T := ContinuousLinearMap.ext fun x =>
        (hz i _ x).trans (hT x).symm
      rwa [heq]
  exact hf.squareSystem

/-- Smooth correlations give square systems on any family of irreducible unitary traces. -/
theorem KPRealizedArchTrace.squareSystem {I : Type} {χ : I → Test → ℂ}
    (hχ : ∀ i, KPRealizedArchTrace (χ i)) :
    IsKPSquareSystem (fun i g => χ i (correlation m g)) := by
  unfold KPRealizedArchTrace at hχ
  choose H a b c σ Z h using hχ
  exact squareSystem_of_family H σ Z (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2)

/-- A finite linear combination of irreducible unitary characters with total
coefficient one. No positivity of the coefficients is required. -/
def KPNormalizedArchTrace (φ : Test → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (η : J → Test → ℂ) (b : J → ℂ),
    (∀ j, KPRealizedArchTrace (η j)) ∧ ∑ j, b j = 1 ∧ ∀ g, φ g = ∑ j, b j * η j g

theorem KPRealizedArchTrace.normalized {φ : Test → ℂ} (hφ : KPRealizedArchTrace φ) :
    KPNormalizedArchTrace φ :=
  ⟨Unit, inferInstance, fun _ => φ, fun _ => 1, fun _ => hφ, by simp, by simp⟩

/-- Simultaneous approximation on the whole family and one normalized
linear combination. The tests are single correlations and have nonnegative
trace in every member of the family. -/
theorem KPNormalizedArchTrace.approximate {φ : Test → ℂ} (hφ : KPNormalizedArchTrace φ)
    {I : Type} {χ : I → Test → ℂ} (hχ : ∀ i, KPRealizedArchTrace (χ i)) :
    ((1 : I → ℂ), (1 : ℂ)) ∈ closure {z : (I → ℂ) × ℂ | ∃ g : Test,
      (∀ i, 0 ≤ (z.1 i).re) ∧ (∀ i, χ i (correlation m g) = z.1 i) ∧
      φ (correlation m g) = z.2} := by
  obtain ⟨J,hJ,η,b,hη,hb,hφ⟩ := hφ
  let _ := hJ
  let f : I ⊕ J → Test → ℂ := Sum.elim χ η
  have hf : ∀ k, KPRealizedArchTrace (f k) := fun k => Sum.rec hχ hη k
  have hq := KPRealizedArchTrace.squareSystem hf
  let L : (I ⊕ J → ℂ) → (I → ℂ) × ℂ :=
    fun v => (fun i => v (.inl i), ∑ j, b j * v (.inr j))
  have hL : Continuous L := by unfold L; fun_prop
  have h1 : L 1 = (1,1) := Prod.ext rfl (by simp [L, hb])
  refine closure_mono ?_ (image_closure_subset_closure_image hL ⟨1,hq.one_mem_closure,h1⟩)
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  exact ⟨g,fun i => hq.nonneg (.inl i) g, fun _ => rfl,hφ _⟩

end Langlands.KazhdanPatterson
