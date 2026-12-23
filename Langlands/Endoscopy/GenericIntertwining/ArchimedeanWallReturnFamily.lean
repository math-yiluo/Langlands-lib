import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallReverse
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGluing

/-! # Regularization in the two parameter spaces of an opposite Weyl pair -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Filter Function

universe u v b d i j

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ σ' : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}

namespace Wall

def identifyEquiv {ν ν' : P.ComplexDual} {η : Q.ComplexDual} (hσ : σ = σ') (hν : ν = ν') :
    (Ind Q τ η).IntertwiningMap (Ind P σ ν) ≃ (Ind Q τ η).IntertwiningMap (Ind P σ' ν') where
  toFun := identify hσ hν
  invFun := identify hσ.symm hν.symm
  left_inv := by subst σ' ν'; exact fun _ => rfl
  right_inv := by subst σ' ν'; exact fun _ => rfl

variable {E : Type i} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type j} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {π : E →L[ℂ] ℂ} {π' : F →L[ℂ] ℂ}
  {r r' : E → P.ComplexDual} {s : E → Q.ComplexDual}
  {W U : ∀ t, (Ind Q τ (s t)).IntertwiningMap (Ind P σ (r t))}

theorem regularizes_identify_iff (hσ : σ = σ') (hr : ∀ t, r t = r' t) :
    Regularizes π (fun t => identify hσ (hr t) (W t)) (fun t => identify hσ (hr t) (U t)) ↔
      Regularizes π W U := by
  have he := funext hr
  subst σ' r'
  rfl

theorem regularizes_reindex_iff (e : F ≃L[ℂ] E) (he : ∀ t, π (e t) = π' t) :
    Regularizes π' (fun t => W (e t)) (fun t => U (e t)) ↔ Regularizes π W U := by
  constructor
  · intro h
    constructor
    · intro t ht
      obtain ⟨x, rfl⟩ := e.surjective t
      exact h.1 x (by rwa [← he])
    · intro t ht
      obtain ⟨x, rfl⟩ := e.surjective t
      have hx := h.2 x (by rwa [← he])
      refine ⟨hx.1, hx.2.1, ?_⟩
      intro a b D L
      have ha : AnalyticAt ℂ (pictureCoefficient a b U D L ∘ e) (e.symm (e x)) := by
        rw [e.symm_apply_apply]
        exact hx.2.2 a b D L
      apply (ha.comp (e.symm.toContinuousLinearMap.analyticAt (e x))).congr
      exact Eventually.of_forall fun y => congrArg (pictureCoefficient a b U D L)
        (e.apply_symm_apply y)
  · intro h
    constructor
    · intro t ht
      exact h.1 (e t) (by rwa [he])
    · intro t ht
      have hx := h.2 (e t) (by rwa [he])
      exact ⟨hx.1, hx.2.1, fun a b D L =>
        (hx.2.2 a b D L).comp (e.toContinuousLinearMap.analyticAt t)⟩

end Wall

namespace WeylLift

open Wall

variable (w : WeylLift P Q)

/-- View an entire reverse family as a family in the forward coordinates with
the original inducing data in its target. -/
def returningFamily (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) :
    (∀ t, w.inverseLift.Operator (w.act σ) t) ≃
      (∀ ν, (Ind Q (w.act σ) (w.parameter ν)).IntertwiningMap (Ind P σ ν)) :=
  (Equiv.piCongrLeft' (fun t => w.inverseLift.Operator (w.act σ) t)
    w.parameterEquiv.symm.toEquiv).trans
      (Equiv.piCongrRight fun ν => identifyEquiv (w.inverse_act σ) (w.inverse_parameter ν))

theorem returningFamily_apply (U : ∀ t, w.inverseLift.Operator (w.act σ) t) (ν : P.ComplexDual) :
    w.returningFamily σ U ν = w.returning (U (w.parameter ν)) := rfl

theorem returning_smul (ν : P.ComplexDual) (U : w.inverseLift.Operator (w.act σ) (w.parameter ν))
    (c : ℂ) : w.returning (c • U) = c • w.returning U := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro D
  apply Subtype.ext
  change (w.returning (c • U) D).val = c • (w.returning U D).val
  rw [returning_apply, returning_apply]
  rfl

theorem regularizes_returning_iff (H : P.splitPart)
    (W U : ∀ t, w.inverseLift.Operator (w.act σ) t) :
    Regularizes (P.wallEval H) (w.returningFamily σ W) (w.returningFamily σ U) ↔
      Regularizes (Q.wallEval (w.split.symm H)) W U := by
  have he (ν : P.ComplexDual) : Q.wallEval (w.split.symm H) (w.parameterEquiv ν) = P.wallEval H ν :=
    congrArg ν (w.split.apply_symm_apply H)
  exact (regularizes_identify_iff (W := fun ν => W (w.parameter ν)) (U := fun ν => U (w.parameter ν))
    (w.inverse_act σ) w.inverse_parameter).trans (regularizes_reindex_iff w.parameterEquiv he)

theorem regularizes_returning_scaled_iff (H : P.splitPart) (c : ℂ → ℂ)
    (W U : ∀ t, w.inverseLift.Operator (w.act σ) t) :
    Regularizes (P.wallEval H) (fun ν => c (ν H) • w.returning (W (w.parameter ν)))
      (w.returningFamily σ U) ↔
    Regularizes (Q.wallEval (w.split.symm H)) (fun t => c (t (w.split.symm H)) • W t) U := by
  rw [← w.regularizes_returning_iff]
  have he : w.returningFamily σ (fun t => c (t (w.split.symm H)) • W t) =
      fun ν => c (ν H) • w.returning (W (w.parameter ν)) := by
    funext ν
    rw [returningFamily_apply, returning_smul,
      show w.parameter ν (w.split.symm H) = ν H from congrArg ν (w.split.apply_symm_apply H)]
  rw [he]

end WeylLift

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
