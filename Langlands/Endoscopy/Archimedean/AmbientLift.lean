import Langlands.Endoscopy.Archimedean.NormalizerLift

/-! # Transport of lifted normalizers between embedded twisted Levi spaces -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean

universe u v w y

namespace NormalizerLift

/-- Transport by the specified ambient element. Only the correcting left
translation `m` is allowed to vary in the target inducing subgroup. -/
def Carries {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
    (B : TwistedSpace G X) (ω : G →* ℂ) {H K : Subgroup G} {Y Z : Type y}
    {C : TwistedSpace H Y} {D : TwistedSpace K Z} (ι : Y → X) (κ : Z → X) (g : G)
    (p : NormalizerLift.{u,y,w} C (ω.comp H.subtype))
    (q : NormalizerLift.{u,y,w} D (ω.comp K.subtype)) : Prop :=
  ∃ (e : p.levi ≃* q.levi) (U : p.rep.Space ≃ₗᵢ[ℂ] q.rep.Space) (m : q.levi),
    (∀ a : p.levi, ((e a).val : G) * g = g * (a.val : G)) ∧
    (∀ (a : p.levi) x, U (p.rep.action a x) = q.rep.action (e a) (U x)) ∧
    B.right (κ q.point) g = B.left ((m.val : G) * g) (ι p.point) ∧
    ∀ x, q.op (U x) = ω g⁻¹ • q.rep.action m (U (p.op x))

end NormalizerLift

open NormalizerLift

/-- Ambient transport composes, is reversible and respects phase. Within
a single equivariantly embedded twisted space it recovers conjugacy. -/
def AmbientLiftStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
    (B : TwistedSpace G X) (ω : G →* ℂ) {H : Subgroup G} {Y : Type y}
    {C : TwistedSpace H Y} (ι : Y → X) (p : NormalizerLift.{u,y,w} C (ω.comp H.subtype)),
    ((∀ h t, ι (C.left h t) = B.left h (ι t)) →
      (∀ t h, ι (C.right t h) = B.right (ι t) h) →
      ∀ r : NormalizerLift.{u,y,w} C (ω.comp H.subtype),
        p.Conjugate r ↔ ∃ h : H, Carries B ω ι ι h p r) ∧
    ∀ {K : Subgroup G} {Z : Type y} {D : TwistedSpace K Z} (κ : Z → X)
      (q : NormalizerLift.{u,y,w} D (ω.comp K.subtype)) (g : G),
      Carries B ω ι κ g p q →
      Carries B ω κ ι g⁻¹ q p ∧
      (∀ z : Circle, Carries B ω ι κ g (p.phase z) (q.phase z)) ∧
      ∀ {J : Subgroup G} {T : Type y} {E : TwistedSpace J T} (τ : T → X)
        (r : NormalizerLift.{u,y,w} E (ω.comp J.subtype)) (f : G),
        Carries B ω κ τ f q r → Carries B ω ι τ (f * g) p r

end Langlands.Endoscopy.Archimedean
