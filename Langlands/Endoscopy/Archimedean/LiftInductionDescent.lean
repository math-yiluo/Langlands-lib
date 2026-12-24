import Langlands.Endoscopy.Archimedean.LiftInduction
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Representation.RealReductive.CyclicVectorFlowLimit

/-! # Descent of the twisted operator under left Levi translation -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
  {B : TwistedSpace G X} {ω : G →* ℂ}

/-- Change the base point of a twisted operator by a left translation. -/
def TwistedIntertwiner.left {ρ : HilbertRepresentation.{u,w} G} {δ : X}
    (T : TwistedIntertwiner B ω ρ δ) (a : G) : TwistedIntertwiner B ω ρ (B.left a δ) where
  op := (ρ.action a).comp T.op
  invertible := ((Group.isUnit a).map ρ.action).mul T.invertible
  intertwines g x := by
    rw [B.ad_left]
    change ρ.action (a * B.ad δ g * a⁻¹) (ρ.action a (T.op x)) =
      ω g • ρ.action a (T.op (ρ.action g x))
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp,
      T.intertwines, map_smul]

namespace NormalizerLift

variable (p : NormalizerLift.{u,v,w} B ω) (hu : p.rep.IsUnitary) (m : p.levi)

/-- Unitary action of the Levi on the inducing Hilbert space. -/
def leviIsometry (h : p.rep.IsUnitary) (a : p.levi) : p.rep.Space ≃ₗᵢ[ℂ] p.rep.Space where
  toLinearEquiv :=
    { toLinearMap := (p.rep.action a).toLinearMap
      invFun := p.rep.action a⁻¹
      left_inv := fun x => by
        change (p.rep.action a⁻¹ * p.rep.action a) x = x
        rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun x => by
        change (p.rep.action a * p.rep.action a⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] }
  norm_map' := h.norm_action a

/-- The left action on a representative of a lifted twisted normalizer element. -/
def leftLevi (h : p.rep.IsUnitary) (a : p.levi) : NormalizerLift.{u,v,w} B ω where
  levi := p.levi
  rep := p.rep
  point := B.left a p.point
  normalizes g := by
    rw [B.ad_left]
    change (a : G) * B.ad p.point g * (a : G)⁻¹ ∈ p.levi ↔ _
    rw [mul_mem_cancel_right (inv_mem a.2), mul_mem_cancel_left a.2, p.normalizes]
  op := p.op.trans (p.leviIsometry h a)
  intertwines g b e x := by
    rw [B.ad_left] at e
    change (a : G) * B.ad p.point g * (a : G)⁻¹ = (b : G) at e
    have he : B.ad p.point g = ↑(a⁻¹ * b * a) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← e]
      group
    change p.rep.action b (p.rep.action a (p.op x)) = ω g • p.rep.action a (p.op (p.rep.action g x))
    rw [← mul_apply_eq_comp, ← map_mul, show b * a = a * (a⁻¹ * b * a) by group,
      map_mul, mul_apply_eq_comp, p.intertwines g _ he, map_smul]

theorem leftLevi_apply (x : p.rep.Space) :
    (p.leftLevi hu m).op x = p.rep.action m (p.op x) := rfl

end NormalizerLift

/-- Changing the representative by a Levi element preserves the conjugacy class.
For fixed ordinary intertwiner the induced operator changes by the corresponding
group action, and the extension to the twisted space stays the same. -/
def LiftInductionDescentStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
    (p : NormalizerLift.{u,v,w} B ω) (hu : p.rep.IsUnitary) (m : p.levi),
    p.Conjugate (p.leftLevi hu m) ∧
    ∀ (P : ParabolicPair R) (hP : P.leviSubgroup = p.levi) (ν : P.ComplexDual)
      (Q : ParabolicPair R) (hQ : Q.leviSubgroup = p.levi) (η : Q.ComplexDual),
      (∀ Y, (η Y).re = 0) →
      (∀ Y x, (p.onLevi Q hQ).action (Q.splitPartExp Y) x = Complex.exp (η Y) • x) →
      ∀ J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space,
        (∀ g x, J ((p.inducedRep Q hQ η).action g x) = (p.inducedRep P hP ν).action g (J x)) →
        ∀ T, p.IsInduced P hP ν Q hQ η J T →
          (p.leftLevi hu m).IsInduced P hP ν Q hQ η J (T.left m) ∧
          ∀ T', (p.leftLevi hu m).IsInduced P hP ν Q hQ η J T' →
            T' = T.left m ∧ ∀ γ x, T'.extend.op γ x = T.extend.op γ x

end Langlands.Endoscopy.Archimedean
