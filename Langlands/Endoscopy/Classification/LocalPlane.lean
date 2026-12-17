import Langlands.Endoscopy.Classification.StandardDegree
import Langlands.Endoscopy.Parameter.ParityExamples

/-! # The two standard planes at the degree-two induction boundary -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Matrix LinearMap.BilinForm

universe u

namespace Index
variable (W : Type u) [Group W] [TopologicalSpace W]

/-- Project onto one of the two special linear factors. The second choice
is the Arthur factor, as in `Parameter.jointEntries`. -/
def planeFactor : Bool → (ASource nonarchimedean W →* SL₂)
  | false => (MonoidHom.snd W SL₂).comp (MonoidHom.fst _ _)
  | true => MonoidHom.snd _ _

/-- The standard representation of the chosen factor, with trivial Weil action. -/
def planeRep (arthur : Bool) : ARep nonarchimedean W 2 := by
  let ρ : AHom nonarchimedean W 2 := SpecialLinearGroup.toGL.comp (planeFactor W arthur)
  have he : aWeil ρ = fun _ => 1 := by
    funext w
    cases arthur <;> exact map_one (SpecialLinearGroup.toGL : SL₂ →* ComplexGL 2)
  refine ⟨ρ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [he]
    intro w
    rw [Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  · rw [he]
    exact continuous_const
  · intro i j
    refine ⟨MvPolynomial.X (arthur, i, j), fun d a => ?_⟩
    rw [MvPolynomial.eval_X]
    cases arthur <;> rfl
  · rw [he, BoundedOnWeil, Set.range_const, closure_singleton]
    exact isCompact_singleton

/-- An actual parameter of the split odd special orthogonal group in three
variables, with symplectic dual standard representation. -/
def plane (arthur : Bool) : (oddSO 1 : Index (Quadratic W)).Param := by
  let ρ := planeRep W arthur
  refine ⟨aClassOf ρ, ρ, rfl, ?_⟩
  change ForOddSO 1 ρ.val
  have form (x y : Fin 2 → ℂ) :
      planeAlternatingForm x y = x 0 * y 1 - x 1 * y 0 := by
    simp [planeAlternatingForm, toBilin'_apply, Fin.sum_univ_two, sub_eq_add_neg]
  refine ⟨⟨Or.inr rfl, planeAlternatingForm, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp [det_fin_two])
  · intro z x y
    let g := planeFactor W arthur z
    change planeAlternatingForm (g.val *ᵥ x) (g.val *ᵥ y) = planeAlternatingForm x y
    calc
      _ = g.val.det * planeAlternatingForm x y := by
        simp only [form, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
        ring
      _ = _ := by rw [g.prop, one_mul]
  · intro x y
    simp [ConjugationData.untwisted, form]
    ring
  · ext z : 1
    exact SpecialLinearGroup.coeToGL_det (planeFactor W arthur z)

end Index
end Langlands.Endoscopy.Classification
