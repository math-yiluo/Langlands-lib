import Langlands.Endoscopy.Parameter.GammaCancellation
import Langlands.Endoscopy.Parameter.PairwiseSymmetry

/-! # Symmetry of the complete pairwise gamma quotient -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n : ℕ}
  (φ : LRep nonarchimedean (weilSubgroup F E) m)
  (χ : LRep nonarchimedean (weilSubgroup F E) n)

theorem monodromyFactor_tensor_comm :
    monodromyFactor.{u,v} F E (tensorL φ χ) = monodromyFactor.{u,v} F E (tensorL χ φ) := by
  let e : Fin (m*n) ≃ Fin (n*m) := finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv)
  apply monodromyFactor_reindex F E _ _ e
  intro t i j
  change (tensorGL (φ.val t, χ.val t)).val i j = (tensorGL (χ.val t, φ.val t)).val (e i) (e j)
  rw [tensorGL_apply, tensorGL_apply]
  simp [e, mul_comm]

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)

/-- The epsilon-free factor for a tensor with the second parameter conjugated. -/
def conjugateTensorFactor : ℂ → ℂ := monodromyFactor.{u,v} F E (tensorL φ (s.conjugateL χ))

private theorem inner_action_mul (a w : weilSubgroup F E) (d : SL₂) :
    χ.val (a,1) * χ.val (a⁻¹ * w * a,d) = χ.val (w,d) * χ.val (a,1) := by
  rw [← map_mul, ← map_mul]
  simp [Prod.mk_mul_mk, ← mul_assoc]

theorem conjugateTensorFactor_comm :
    s.conjugateTensorFactor.{u,v} φ χ = s.conjugateTensorFactor.{u,v} χ φ := by
  unfold conjugateTensorFactor
  rw [← monodromyFactor_conjugate F E s.action s.norm_action (tensorL φ (s.conjugateL χ))
    (tensorL (s.conjugateL φ) (s.conjugateL (s.conjugateL χ))) (fun _ _ => rfl),
    monodromyFactor_tensor_comm]
  apply monodromyFactor_congr F E _ _ (tensorGL (χ.val (s.square,1),1))
  rintro ⟨w,d⟩
  apply tensorGL_intertwine
  · change χ.val (s.square,1) * χ.val (s.action (s.action w),d) = χ.val (w,d) * χ.val (s.square,1)
    rw [s.action_action, inner_action_mul]
  · rw [one_mul, mul_one]

theorem conjugateTensorFactor_lift (t : QuadraticWeilLift F E) :
    t.conjugateTensorFactor.{u,v} φ χ = s.conjugateTensorFactor.{u,v} φ χ := by
  obtain ⟨a,rfl⟩ := s.exists_translate t
  apply monodromyFactor_congr F E _ _ (tensorGL (1,χ.val (a,1)))
  rintro ⟨w,d⟩
  apply tensorGL_intertwine
  · rw [one_mul, mul_one]
  · change χ.val (a,1) * χ.val ((s.translate a).action w,d) = χ.val (s.action w,d) * χ.val (a,1)
    rw [s.translate_action, inner_action_mul]

variable (A : ARep nonarchimedean (weilSubgroup F E) m)
  (B : ARep nonarchimedean (weilSubgroup F E) n)
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

theorem pairRatio_eq (z : ℂ) : s.pairRatio.{u,v} A B ψ μ z =
    s.conjugateTensorFactor.{u,v} (associatedArtinRep (diagonalA A)) (associatedArtinRep (diagonalA B)) z /
    s.conjugateTensorFactor.{u,v} (associatedArtinRep (swapRep A)) (associatedArtinRep (swapRep B)) z := by
  unfold pairRatio
  rw [normalizedGamma_div F E _ _ ψ μ 1 (fun _ => by rw [one_mul, mul_one, pair_lambda])]
  unfold pairNumerator pairDenominator conjugateTensorFactor
  rw [associatedArtinRep_conjugateTensor, associatedArtinRep_conjugateTensor]

theorem pairRatio_comm : s.pairRatio.{u,v} A B ψ μ = s.pairRatio.{u,v} B A ψ μ := by
  funext z
  rw [pairRatio_eq, pairRatio_eq, s.conjugateTensorFactor_comm _ _,
    s.conjugateTensorFactor_comm (associatedArtinRep (swapRep A)) _]

theorem pairRatio_lift (r : QuadraticWeilLift F E) :
    r.pairRatio.{u,v} A B ψ μ = s.pairRatio.{u,v} A B ψ μ := by
  funext z
  rw [pairRatio_eq, pairRatio_eq, conjugateTensorFactor_lift _ _ s r,
    conjugateTensorFactor_lift _ _ s r]

theorem pairRatio_auxiliary (ψ' : AdditiveCharacter F E) (μ' : HaarMeasure F E) :
    s.pairRatio.{u,v} A B ψ' μ' = s.pairRatio.{u,v} A B ψ μ := by
  funext z
  rw [pairRatio_eq, pairRatio_eq]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
