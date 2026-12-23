import Langlands.Stabilization.Singular.InnerTransporter

/-! # Change of the transporter cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [NumberField F]
  {G D I : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)
local notation "act" => TensorGaloisPoint.conjugate F Ω (Adeles F)

/-- A cocycle in the twist of the geometric adelic group by `z`.
Conjugation can be evaluated at any lift of a quotient coefficient. -/
def IsTwistedAdelicCocycle (z : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I))
    (b : Γ → OverAdeles F I) : Prop :=
  IsLocallyConstant b ∧ ∀ σ τ t, centreProjection F I t = z.val σ →
    b (σ * τ) = b σ * (t * act I σ (b τ) * t⁻¹)

/-- A transporter and a locally constant representative of its class in fixed coordinates. -/
def TransporterChart.IsRepresentative {d : D ⟶ G} {y : Lie.AffinePoints G Ω}
    (c : TransporterChart d y I) (γA : AdelicGroupPoints F G) (g : OverAdeles F D)
    (z : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I)) : Prop :=
  TransporterChart.Transports d y γA g ∧ IsLocallyConstant z.val ∧
  ∀ σ, ∃ (u : OverAdeles F D) (t : OverAdeles F I),
    c.IsLift σ u ∧ c.i t = g * (act D σ g)⁻¹ * u ∧ centreProjection F I t = z.val σ

/-- A point of the transporter between two adelic elements over the geometric adeles. -/
def SemisimpleDatum.Carries (r : SemisimpleDatum F G) (γA γB : AdelicGroupPoints F G)
    (h : OverAdeles F r.D) : Prop :=
  let d := r.D.affinePointsTarget r.d (CommAlgCat.of F B)
  let ext := TensorGaloisPoint.extend F Ω (Adeles F) G
  d h * ext γA * (d h)⁻¹ = ext γB

/-- The difference torsor of §6.4 gives the cocycle product of §§2.3–2.4. -/
def TransporterVariationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (γA γB : AdelicGroupPoints F G), r.InClass γA → r.InClass γB →
    (∃ h, r.Carries γA γB h) ∧
    ∀ (c : TransporterChart r.d r.geometricPoint r.I), r.Compatible c →
    ∀ g z, c.IsRepresentative γA g z → ∀ h, r.Carries γA γB h →
      ∃ b z', IsTwistedAdelicCocycle z b ∧ c.IsRepresentative γB (g * h⁻¹) z' ∧
        ∀ σ, c.i (b σ) = g * h⁻¹ * TensorGaloisPoint.conjugate F (AlgebraicClosure F)
            (Adeles F) r.D σ h * g⁻¹ ∧
          z'.val σ = centreProjection F r.I (b σ) * z.val σ

end Langlands.Stabilization.Singular
