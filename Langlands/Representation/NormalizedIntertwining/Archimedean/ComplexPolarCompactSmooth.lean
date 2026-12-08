import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexCompactMellin
import Langlands.Global.ArchimedeanPlaceRestriction
import Langlands.Covering.KazhdanPatterson.DeterminantInsertion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # The complex polar compact chart in the archimedean matrix group -/

open Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands

private theorem contDiffOn_matrix_entries {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {S : Set V}
    {f : V → Matrix (Fin n) (Fin n) 𝕜}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) S) : ContDiffOn ℝ ∞ f S := by
  let e : (Fin n → Fin n → 𝕜) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜 := Matrix.ofLinearEquiv ℝ
  exact e.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => h i j)

namespace KazhdanPatterson

/-- Insertion into a larger matrix group with identity on the complement is smooth
in the unit-group charts. -/
theorem contMDiff_glCoordinateEmbedding {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (e : Fin m ↪ Fin n) :
    ContMDiff 𝓘(ℝ, Matrix (Fin m) (Fin m) 𝕜) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
      (glCoordinateEmbedding (R := 𝕜) e) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff _ _ _ (coordinateMatrixEmbedding (R := 𝕜) e ∘ Units.val)
  have he : ContDiff ℝ ∞ (coordinateMatrixEmbedding (R := 𝕜) e) := by
    rw [← contDiffOn_univ]
    apply contDiffOn_matrix_entries
    intro i j
    by_cases h : i ∈ range e ∧ j ∈ range e
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
      simp only [coordinateMatrixEmbedding_apply_inside]
      let ev : Matrix (Fin m) (Fin m) 𝕜 →ₗ[ℝ] 𝕜 :=
        { toFun := fun A => A a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact ev.toContinuousLinearMap.contDiff.contDiffOn
    · have h' : i ∉ range e ∨ j ∉ range e := not_and_or.mp h
      simp only [coordinateMatrixEmbedding_apply_outside _ _ _ _ h']
      exact contDiffOn_const
  exact he.contMDiff.comp Units.contMDiff_val

end KazhdanPatterson

namespace NormalizedIntertwining.Archimedean.ComplexRankOne

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Global.RankinSelbergGlobal (complexPlaceGL)

local notation "CM" n => Matrix (Fin n) (Fin n) ℂ
local notation "strip" => Set.prod (Ioo (-1 : ℝ) 1) (univ : Set ℝ)

private theorem contDiffOn_polarCompact_val :
    ContDiffOn ℝ ∞ (fun p => (polarCompact p : CM 2)) strip := by
  have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.arcsin p.1) strip := by
    refine Real.contDiffOn_arcsin.comp contDiff_fst.contDiffOn ?_
    intro p hp
    have ht : p.1 ∈ Ioo (-1 : ℝ) 1 := hp.1
    simp [ht.1.ne', ht.2.ne]
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (Real.sin (Real.arcsin p.1) : ℂ)) strip :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_sin.comp_contDiffOn ha)
  have hc : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => (Real.cos (Real.arcsin p.1) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
      strip := (Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_cos.comp_contDiffOn ha)).mul
        (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp.contDiffOn)
  have hsc := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hs).neg
  have hcc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hc
  apply contDiffOn_matrix_entries
  intro i j
  fin_cases i <;> fin_cases j
  · exact hcc
  · exact hsc
  · exact hs
  · exact hc

/-- The polar compact chart is smooth in the real manifold of complex matrix units
on the strip where the first coordinate lies strictly between `-1` and `1`. -/
theorem contMDiffOn_polarCompact_toUnits :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, CM 2) ∞
      (fun p => Unitary.toUnits (polarCompact p)) strip := by
  let h := Units.isOpenEmbedding_val (R := CM 2)
  have he := (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, CM 2)) (n := ∞) h).comp
    (contDiffOn_polarCompact_val.contMDiffOn)
      (show MapsTo (fun p => (polarCompact p : CM 2)) strip (range (Units.val : (CM 2)ˣ → CM 2))
        from fun p _ => ⟨Unitary.toUnits (polarCompact p), rfl⟩)
  apply he.congr
  intro p _
  exact (h.toOpenPartialHomeomorph_left_inv (f := Units.val)
    (x := Unitary.toUnits (polarCompact p))).symm

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Insert the polar compact chart on two coordinates at one complex place. -/
def complexPlacePolarCompact (w : {w : NumberField.InfinitePlace K // w.IsComplex})
    (e : Fin 2 ↪ Fin n) (p : ℝ × ℝ) : ArchimedeanGL K n :=
  complexPlaceGL K n w (KazhdanPatterson.glCoordinateEmbedding e (Unitary.toUnits (polarCompact p)))

/-- The chart is continuous on the whole plane, so it admits a lift through a covering map
from a chosen lift of one point. -/
theorem continuous_complexPlacePolarCompact
    (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin n) :
    Continuous (complexPlacePolarCompact w e) := by
  have h : Continuous (fun p => Unitary.toUnits (polarCompact p)) := by
    apply (Units.isOpenEmbedding_val (R := CM 2)).isEmbedding.continuous_iff.mpr
    exact continuous_subtype_val.comp continuous_polarCompact
  exact (((contMDiff_complexPlaceGL w).comp
    (KazhdanPatterson.contMDiff_glCoordinateEmbedding e)).continuous).comp h

/-- The inserted polar compact chart is smooth on the same strip in the mixed
archimedean unit-group charts. -/
theorem contMDiffOn_complexPlacePolarCompact
    (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin n) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ArchimedeanMatrix K n) ∞
      (complexPlacePolarCompact w e) strip :=
  ((contMDiff_complexPlaceGL w).comp (KazhdanPatterson.contMDiff_glCoordinateEmbedding e)).comp_contMDiffOn
    contMDiffOn_polarCompact_toUnits

end NormalizedIntertwining.Archimedean.ComplexRankOne
end Langlands
