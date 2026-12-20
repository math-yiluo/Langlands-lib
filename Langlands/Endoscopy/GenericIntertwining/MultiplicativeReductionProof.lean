import Langlands.Endoscopy.GenericIntertwining.MultiplicativeReductionStatement

/-! # Proof of the reduction of multiplicativity -/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

theorem multiplicativeReduction : MultiplicativeReductionStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D E F a b w p Q₂ Q₃ Q₃' h₁ h₁' h₂ h π κ₁ κ₂ κ A₁ B A A₂
    hmult hconj hcoc
  have s₁ : ∀ x, (h₁'.left π κ₁) x = κ₁ • (h₁'.left π 1) x := by
    intro x
    show κ₁ • (h₁'.conjugator.left π).toIntertwiningMap x =
      κ₁ • ((1 : ℂ) • (h₁'.conjugator.left π).toIntertwiningMap x)
    rw [one_smul]
  have s₂ : ∀ x, (h₁.left π κ₁) x = κ₁ • (h₁.left π 1) x := by
    intro x
    show κ₁ • (h₁.conjugator.left π).toIntertwiningMap x =
      κ₁ • ((1 : ℂ) • (h₁.conjugator.left π).toIntertwiningMap x)
    rw [one_smul]
  unfold Lift.Transports.normalized
  rw [← hmult, hcoc]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have hc : (h₁'.left π 1) (B (A₁ f)) = A₂ ((h₁.left π 1) (A₁ f)) :=
    congrArg (fun T : (Q₂.toParabolic.ind π).IntertwiningMap (Q₃'.toParabolic.ind (a.act π)) =>
      T (A₁ f)) hconj
  show (F.map (p.cast π)) ((h₂.left (a.act π) κ₂) ((h₁'.left π κ₁) (B (A₁ f)))) =
    (F.map (p.cast π)) ((h₂.left (a.act π) κ₂) (A₂ ((h₁.left π κ₁) (A₁ f))))
  rw [s₁, hc, ← map_smul, ← s₂]

end Langlands.Endoscopy.GenericIntertwining
