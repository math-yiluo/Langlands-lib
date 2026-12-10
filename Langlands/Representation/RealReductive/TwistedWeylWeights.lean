import Langlands.Representation.RealReductive.TwistedWeylTorus
import Langlands.Representation.RealReductive.TwistedWeylJacobian
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure

/-! # The real Jacobian and Haar invariance in the graph coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure LinearMap
open scoped Matrix.Norms.L2Operator Matrix

variable {n : ℕ}
local notation "A" => MatrixAlgebra n
local notation "B" => ExtensionAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "κ" => compactInvolution n
local notation "Reg" => ClozelRealPlace.IsRegular
local notation "traceForm" => productTraceForm Unit n

private theorem traceForm_comm (X Y : A) : traceForm X Y = traceForm Y X := by
  simp only [productTraceForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.trace_mul_comm]

private theorem traceForm_star_star (X Y : A) : traceForm (star X) (star Y) = traceForm X Y := by
  simp only [productTraceForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (Matrix.trace ((X i)ᴴ * (Y i)ᴴ)).re = (Matrix.trace (X i * Y i)).re
  rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rfl

private theorem traceForm_star_left (X Y : A) : traceForm (star X) Y = traceForm X (star Y) := by
  rw [← traceForm_star_star X (star Y), star_star]

def graphTraceForm (W : Submodule ℝ A) : LinearMap.BilinForm ℝ (W.map (graphLieMap n)) :=
  (traceForm).comp (W.subtype.comp (graphLieEquivOn W).symm.toLinearMap)
    (W.subtype.comp (graphLieEquivOn W).symm.toLinearMap)

def graphPositiveForm (W : Submodule ℝ A) : LinearMap.BilinForm ℝ (W.map (graphLieMap n)) :=
  (traceForm).comp (W.subtype.comp (graphLieEquivOn W).symm.toLinearMap)
    ((κ).linear.comp (W.subtype.comp (graphLieEquivOn W).symm.toLinearMap))

private theorem graphTraceForm_nondegenerate {W : Submodule ℝ A}
    (hstar : ∀ X ∈ W, star X ∈ W) : (graphTraceForm W).Nondegenerate := by
  have hinj (X : W.map (graphLieMap n))
      (hX : traceForm ((graphLieEquivOn W).symm X : A) (star ((graphLieEquivOn W).symm X : A)) = 0) :
      X = 0 := by
    apply (graphLieEquivOn W).symm.injective
    apply Subtype.ext
    rw [map_zero]
    exact eq_zero_of_productTraceForm_conjTranspose hX
  refine ⟨?_, ?_⟩
  · intro X hX
    let Z := (graphLieEquivOn W).symm X
    let Y := (graphLieEquivOn W) ⟨star (Z : A), hstar Z Z.2⟩
    apply hinj X
    have he := hX Y
    change traceForm (Z : A) ((graphLieEquivOn W).symm Y : A) = 0 at he
    rw [show (graphLieEquivOn W).symm Y = _ from (graphLieEquivOn W).symm_apply_apply _] at he
    exact he
  · intro Y hY
    let Z := (graphLieEquivOn W).symm Y
    let X := (graphLieEquivOn W) ⟨star (Z : A), hstar Z Z.2⟩
    apply hinj Y
    have he := hY X
    change traceForm ((graphLieEquivOn W).symm X : A) (Z : A) = 0 at he
    rw [show (graphLieEquivOn W).symm X = _ from (graphLieEquivOn W).symm_apply_apply _,
      traceForm_comm] at he
    exact he

private theorem graphPositiveForm_diag_eq_zero {W : Submodule ℝ A}
    (X : W.map (graphLieMap n)) (hX : graphPositiveForm W X X = 0) : X = 0 := by
  change traceForm ((graphLieEquivOn W).symm X : A) ((κ) ((graphLieEquivOn W).symm X : A)) = 0 at hX
  rw [compactInvolution_apply_eq_star] at hX
  apply (graphLieEquivOn W).symm.injective
  apply Subtype.ext
  rw [map_zero]
  exact eq_zero_of_productTraceForm_conjTranspose hX

section GraphForms

variable {P : Subgroup (ComplexGroup n)}
  {hP : ∀ (g : ComplexGroup n), g ∈ P → (compactInvolution n).inverseUnits g ∈ P}
  {W : Submodule ℝ (MatrixAlgebra n)}
  (h : IsExpLieAlgebra (liftToExtension P hP) (W.map (graphLieMap n)))

private theorem graphTraceForm_adjoint (g : liftToExtension P hP) (X Y : W.map (graphLieMap n)) :
    graphTraceForm W (h.adjoint g X) (h.adjoint g Y) = graphTraceForm W X Y := by
  change traceForm ((graphLieEquivOn W).symm (h.adjoint g X) : A)
    ((graphLieEquivOn W).symm (h.adjoint g Y) : A) =
      traceForm ((graphLieEquivOn W).symm X : A) ((graphLieEquivOn W).symm Y : A)
  rcases even_or_odd P hP g with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [adjoint_evenIn_apply h, adjoint_evenIn_apply h, productTraceForm_conj]
  · simp only [adjoint_oddIn_apply h, compactTwistLinear_apply,
      map_neg, LinearMap.neg_apply, neg_neg, productTraceForm_conj, traceForm_star_star]

include h in
theorem isMulRightInvariant_extension [MeasurableSpace (liftToExtension P hP)]
    [BorelSpace (liftToExtension P hP)] (μ : Measure (liftToExtension P hP)) [μ.IsHaarMeasure]
    [μ.Regular] (hstar : ∀ X ∈ W, star X ∈ W) : μ.IsMulRightInvariant :=
  h.isMulRightInvariant_of_adjointPreserves μ (graphTraceForm W)
    (graphTraceForm_nondegenerate hstar) (graphTraceForm_adjoint h)

private theorem graphPositiveForm_adjoint_oddIn (u : P) (hu : (u : G) ∈ K)
    (X Y : W.map (graphLieMap n)) :
    graphPositiveForm W (h.adjoint (oddIn P hP u) X) (h.adjoint (oddIn P hP u) Y) =
      graphPositiveForm W X Y := by
  have hu' := (mem_compactUnitary_iff_star u.val).mp hu
  have hc (Z : A) : star ((u.val : A) * Z * ((u.val⁻¹ : G) : A)) =
      (u.val : A) * star Z * ((u.val⁻¹ : G) : A) := by
    simp only [star_mul, ← Units.coe_star, star_inv, hu', inv_inv, mul_assoc]
  change traceForm ((graphLieEquivOn W).symm (h.adjoint (oddIn P hP u) X) : A)
    ((κ) ((graphLieEquivOn W).symm (h.adjoint (oddIn P hP u) Y) : A)) =
      traceForm ((graphLieEquivOn W).symm X : A) ((κ) ((graphLieEquivOn W).symm Y : A))
  simp only [adjoint_oddIn_apply h, compactInvolution_apply_eq_star, compactTwistLinear_apply,
    hc, star_star, map_neg, LinearMap.neg_apply, neg_neg,
    productTraceForm_conj, traceForm_star_left]

/-- The operator `1 - Ad(u ⋊ θ)` in the original Lie algebra coordinates. -/
def translatedOperator (u : P) : W →ₗ[ℝ] W :=
  (graphLieEquivOn W).symm.conj (LinearMap.id - (h.adjoint (oddIn P hP u)).toLinearMap)

theorem translatedOperator_apply (u : P) (X : W) :
    (translatedOperator h u X : A) = (X : A) + (κ).twistLinear u.val (X : A) := by
  change ((graphLieEquivOn W).symm ((graphLieEquivOn W X) -
    h.adjoint (oddIn P hP u) ((graphLieEquivOn W) X)) : A) = _
  rw [map_sub, (graphLieEquivOn W).symm_apply_apply, Submodule.coe_sub,
    adjoint_oddIn_apply h, (graphLieEquivOn W).symm_apply_apply, sub_neg_eq_add]

private theorem adjoint_inv (g : liftToExtension P hP) : h.adjoint g⁻¹ = (h.adjoint g).symm := by
  apply LinearEquiv.ext
  intro X
  apply (h.adjoint g).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [h.adjoint_val, Subgroup.coe_inv, inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
  rw [mul_assoc, Units.mul_inv, mul_one]

theorem finrank_torusLieInExtension {a : G} (hWT : squareTorusLie a ≤ W) :
    Module.finrank ℝ (torusLieInExtension a W) = Module.finrank ℝ (squareTorusLie a) := by
  rw [torusLieInExtension, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_eq_right.mpr (Submodule.map_mono hWT)]
  exact (graphLieEquivOn (squareTorusLie a)).finrank_eq.symm

set_option maxHeartbeats 800000 in
theorem weylDenominator_oddT_eq_abs_coeff {a : G} (ha : a ∈ K) (hr : Reg (a * a))
    (hTP : squareTorus a ≤ P) (hWT : squareTorusLie a ≤ W) (t : squareTorus a)
    (ht : Reg (t.val * t.val)) :
    |h.weylDenominator (torusLieInExtension a W) (oddT P hP hTP t).val| =
        |(translatedOperator h (⟨t.val, hTP t.2⟩ : P)).charpoly.coeff (Module.finrank ℝ (squareTorusLie a))| ∧
      h.weylDenominator (torusLieInExtension a W) (oddT P hP hTP t).val ≠ 0 := by
  let Wext := torusLieInExtension a W
  let u : P := ⟨t.val, hTP t.2⟩
  let L := h.adjoint (oddIn P hP u)
  have hu : (u : G) ∈ K := (mem_squareTorus.mp t.2).1
  have hLie := compactTwistedCentralizerLie_eq_of_regular_commute ha hu hr ht
    (squareTorus_commute hr (self_mem_squareTorus ha) t.2)
  have hFix (X : W.map (graphLieMap n)) : X ∈ Wext ↔ L X = X := by
    rw [mem_torusLieInExtension_iff]
    change ((graphLieEquivOn W).symm X : A) ∈ twistedCentralizerLie κ a ↔ _
    rw [hLie]
    let Y : A := (graphLieEquivOn W).symm X
    have he : L X = X ↔ ((graphLieEquivOn W).symm (L X) : A) = Y := by
      exact ⟨fun hX => congrArg (fun Z => ((graphLieEquivOn W).symm Z : A)) hX,
        fun hX => (graphLieEquivOn W).symm.injective (Subtype.ext hX)⟩
    rw [he]
    change Y + (κ).twistLinear t.val Y = 0 ↔
      ((graphLieEquivOn W).symm (h.adjoint (oddIn P hP u) X) : A) = Y
    rw [adjoint_oddIn_apply h]
    exact eq_neg_iff_add_eq_zero.symm.trans eq_comm
  have hH := isAbelianLieSubgroup_torusInExtension P hP ha hr hTP hWT h
  have hm := h.le_comap_of_mem hH (oddT P hP hTP t).2
  rw [oddT_val, adjoint_inv h] at hm
  have hd := transverseDet_eq_abs_coeff L Wext hFix (graphPositiveForm W)
    graphPositiveForm_diag_eq_zero (graphPositiveForm_adjoint_oddIn h u hu) hm
  have he : h.weylDenominator Wext (oddT P hP hTP t).val = (Wext.mapQ Wext _ hm).det := by
    rw [h.weylDenominator_eq_of_mem hH (oddT P hP hTP t).2]
    congr 1
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Wext.mkQ_surjective q
    change Wext.mkQ (x - h.adjoint ((oddT P hP hTP t).val)⁻¹ x) = Wext.mkQ (x - L.symm x)
    rw [adjoint_inv h]
    rfl
  have hc : (translatedOperator h u).charpoly = (LinearMap.id - L.toLinearMap).charpoly :=
    (graphLieEquivOn W).symm.charpoly_conj _
  rw [he, hc, ← finrank_torusLieInExtension hWT]
  exact hd

end GraphForms

end Langlands.RealReductive.TwistedWeyl
