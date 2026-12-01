import Langlands.AllFieldBZ.Representation.Tensor.GLRefinement
import Langlands.Representation.Classification.UniformRefinementLeviTransport

/-! Nested shuffle tensors under actual inverse Weyl transport. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.ShuffleRefinement

open Langlands.GeneralLinear Langlands.Geometric
open Langlands.CuspidalSupport (transport leviConjugation)
open Langlands.Classification.ShuffleRefinement (refinementTargetIndex
  refinementBlockEquiv source_size_eq_of_dvd conjugatesLevi_flatten_uniform
  flattenedLeviProductEquiv_leviConjugation_symm)

universe uF uV

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)
variable {m r : ℕ} (hr : 0 < r)
variable (B : BlockShape (m * r)) (w : Equiv.Perm (Fin (m * r)))
variable (S : BlockRefinement B)
variable (hS : sourceLevi F.Carrier B (BlockShape.uniform m r hr) w =
  refinedLevi F.Carrier B S)
variable (hw : IsMinimalRepresentative B (BlockShape.uniform m r hr) w)
variable (hdiv : ∀ j i, r ∣ (S j).size i)

set_option maxHeartbeats 800000 in
include hw in
/-- The target tensor is equivalent to the nested tensor of its factors,
pulled from the flattened source by actual inverse Weyl conjugation. -/
def uniformRefinementTensorEquiv :
    letI := T.topology
    ∀ σ : Fin m → SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier),
      let τ := fun j i =>
        ((source_size_eq_of_dvd hr B w S hS j i (hdiv j i)).symm ▸
          σ (refinementTargetIndex hr B w S j i) :
            SmoothRep.{0,uF,uV} ℂ (GeneralLinear ((S j).size i) F.Carrier))
      Representation.Equiv
        (FiniteTensor.external (fun t => (σ t).representation))
        (transport (B.flatten S) (BlockShape.uniform m r hr) w
          (conjugatesLevi_flatten_uniform hr B w S hS hdiv)
          ((FiniteTensor.external
            (fun j => FiniteTensor.external (fun i => (τ j i).representation))).comp
              (flattenedLeviProductEquiv F.Carrier B S).toMonoidHom)) := by
  letI := T.topology
  intro σ
  let C := BlockShape.uniform m r hr
  let e := refinementBlockEquiv hr B w S hS hdiv
  let hs := fun q : (j : Fin B.length) × Fin (S j).length =>
    source_size_eq_of_dvd hr B w S hS q.1 q.2 (hdiv q.1 q.2)
  let τ := fun j i => ((hs ⟨j, i⟩).symm ▸ σ (e ⟨j, i⟩) :
    SmoothRep.{0,uF,uV} ℂ (GeneralLinear ((S j).size i) F.Carrier))
  let ρ := FiniteTensor.external
    (fun j => FiniteTensor.external (fun i => (τ j i).representation))
  let E := FiniteTensor.glRefinementEquiv F T C B S e hs σ
  refine Representation.Equiv.mk E.toLinearEquiv fun z => ?_
  have he := E.isIntertwining' (C.leviRefinementEquiv B S e hs F.Carrier z)
  change E.toLinearMap.comp
      ((FiniteTensor.external (fun t => (σ t).representation))
        ((C.leviRefinementEquiv B S e hs F.Carrier).symm
          (C.leviRefinementEquiv B S e hs F.Carrier z))) =
    (ρ ((refinedLeviEquiv F.Carrier B S).symm
      (C.leviRefinementEquiv B S e hs F.Carrier z))).comp E.toLinearMap at he
  rw [MulEquiv.symm_apply_apply] at he
  change E.toLinearMap.comp
      ((FiniteTensor.external (fun t => (σ t).representation)) z) =
    (ρ (flattenedLeviProductEquiv F.Carrier B S
      ((leviConjugation (B.flatten S) C w
        (conjugatesLevi_flatten_uniform hr B w S hS hdiv)).symm z))).comp E.toLinearMap
  rw [flattenedLeviProductEquiv_leviConjugation_symm hr B w S hS hw hdiv]
  simpa only [BlockShape.leviRefinementEquiv, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply] using he

end Langlands.AllFieldBZ.Classification.ShuffleRefinement
