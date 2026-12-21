import Langlands.Endoscopy.TwistedSpace
import Langlands.Representation.RealReductive.Representation
import Mathlib.Analysis.Complex.Circle

/-! # Unitary lifts of twisted normalizers, conjugation and essentiality -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]

/-- A representative of a lifted twisted Weyl element, with the subgroup and its
representation allowed to vary. For an elliptic triple the reflection subgroup
is trivial and the lifted R-element is represented by such a pair `(op, point)`
modulo the left action of `levi`. -/
structure NormalizerLift (B : TwistedSpace G X) (ω : G →* ℂ) where
  levi : Subgroup G
  rep : HilbertRepresentation.{u,w} levi
  point : X
  normalizes : ∀ g : G, B.ad point g ∈ levi ↔ g ∈ levi
  op : rep.Space ≃ₗᵢ[ℂ] rep.Space
  intertwines : ∀ g h : levi, B.ad point g = h → ∀ x,
    rep.action h (op x) = ω g • op (rep.action g x)

namespace NormalizerLift
variable {B : TwistedSpace G X} {ω : G →* ℂ} (p q : NormalizerLift.{u,v,w} B ω)

/-- Scalar multiplication on a complex normed space by a unit complex number. -/
def rotation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (z : Circle) : V ≃ₗᵢ[ℂ] V where
  toLinearEquiv := LinearEquiv.smulOfUnit (Circle.toUnits z)
  norm_map' x := by change ‖(z : ℂ) • x‖ = ‖x‖; simp [norm_smul]

/-- The circle changes the lift while keeping the normalizing point fixed. -/
def phase (z : Circle) : NormalizerLift.{u,v,w} B ω where
  levi := p.levi
  rep := p.rep
  point := p.point
  normalizes := p.normalizes
  op := p.op.trans (rotation z)
  intertwines g h e x := by
    change p.rep.action h ((z : ℂ) • p.op x) = ω g • (z : ℂ) • p.op (p.rep.action g x)
    rw [map_smul, p.intertwines g h e, smul_comm]

theorem phase_apply (z : Circle) (x : p.rep.Space) : (p.phase z).op x = (z : ℂ) • p.op x := rfl

/-- Conjugate by `g`, change the Hilbert realization by the unitary `U`, and
allow a left translate by `m` in the target Levi. The point equation is
`q.point * g = m * g * p.point`, written using the two torsor actions.
The scalar is evaluated on the right multiplier `g⁻¹` in the normalizer action. -/
def Conjugate : Prop :=
  ∃ (g : G) (e : p.levi ≃* q.levi) (U : p.rep.Space ≃ₗᵢ[ℂ] q.rep.Space) (m : q.levi),
    (∀ a : p.levi, (e a : G) * g = g * (a : G)) ∧
    (∀ (a : p.levi) x, U (p.rep.action a x) = q.rep.action (e a) (U x)) ∧
    B.right q.point g = B.left ((m : G) * g) p.point ∧
    ∀ x, q.op (U x) = ω g⁻¹ • q.rep.action m (U (p.op x))

/-- Essentiality in the case of trivial reflection subgroup. -/
def Essential : Prop := ∀ z : Circle, p.Conjugate (p.phase z) → z = 1

/-- For a conjugating element `a` in the Levi and `b = ad(point) a`, left
translation by `b * a⁻¹` cancels the conjugation of the normalizer pair. -/
def InnerTranslate : Prop :=
  ∀ a b : p.levi, B.ad p.point a = b →
      B.right p.point a = B.left (((b * a⁻¹ : p.levi) : G) * a) p.point ∧
      ∀ x, p.op (p.rep.action a x) = ω (a : G)⁻¹ •
        p.rep.action (b * a⁻¹) (p.rep.action a (p.op x))

end NormalizerLift

/-- Conjugacy of representatives is an equivalence relation compatible with
phase changes. Essentiality is invariant, and on essential classes the phase
of a lift relative to another representative is unique. -/
def LiftConjugacyStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    (B : TwistedSpace G X) (ω : G →* ℂ),
    Equivalence (fun p q : NormalizerLift.{u,v,w} B ω => p.Conjugate q) ∧
    ∀ (p q : NormalizerLift.{u,v,w} B ω),
    p.InnerTranslate ∧
    (∀ z : Circle, (p.phase z).Conjugate (q.phase z) ↔ p.Conjugate q) ∧
    (p.Conjugate q → (p.Essential ↔ q.Essential)) ∧
    (∀ z : Circle, (p.phase z).Essential ↔ p.Essential) ∧
    (p.Essential → ∀ z t : Circle, (p.phase z).Conjugate (q.phase t) → p.Conjugate q → z = t)

end Langlands.Endoscopy.Archimedean
