import Langlands.Endoscopy.TwistedTransferFactor.QuotientCycles
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The comparison cocycle with values in the dual of the pullback torus -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open _root_.Topology
universe u v w y z

/-- Two maps from the common torus into the auxiliary and original dual tori,
with Weil-stable anti-diagonal image. -/
structure DualPullback (W : Type u) (T : Type v) (B : Type w) (C : Type y) [Group W]
    [CommGroup T] [CommGroup B] [CommGroup C] [MulDistribMulAction W B] [MulDistribMulAction W C] where
  i : T →* B
  j : T →* C
  stable : ∀ (w : W) t, ∃ t', i t' = w • i t ∧ j t' = w • j t

namespace DualPullback

variable {W : Type u} {T : Type v} {B : Type w} {C : Type y} [Group W] [CommGroup T]
  [CommGroup B] [CommGroup C] [MulDistribMulAction W B] [MulDistribMulAction W C]
  (P : DualPullback W T B C)

/-- The anti-diagonal relation identifies the two images of the common torus. -/
def quotient : StableQuotient W (B × C) where
  N := ((invMonoidHom.comp P.i).prod P.j).range
  stable := by
    rintro w _ ⟨t,rfl⟩
    obtain ⟨u,hu,ku⟩ := P.stable w t
    refine ⟨u, ?_⟩
    change ((P.i u)⁻¹, P.j u) = (w • (P.i t)⁻¹, w • P.j t)
    rw [hu, ku, smul_inv']

/-- Descent of the ordered pair of coordinates, inverting the auxiliary one. -/
def IsParameter {U : Type z} [Group U] (p : U →* W) (r : U → B) (s : U → C)
    (a : W → P.quotient.Q) : Prop := ∀ x, a (p x) = P.quotient.proj ((r x)⁻¹, s x)

end DualPullback

/-- Continuous descent, the cocycle law, and simultaneous change of both sections
and of the auxiliary embedding. -/
def DualDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {T : Type v} [CommGroup T]
    {B : Type w} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    {C : Type y} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    [MulDistribMulAction W B] [MulDistribMulAction W C] (P : DualPullback W T B C)
    {U : Type z} [Group U] [TopologicalSpace U] (p : U →* W), IsQuotientMap p →
    ∀ (r : U → B) (s : U → C), Continuous r → Continuous s →
    (∀ x y, r (x * y) = r x * p x • r y) → (∀ x y, s (x * y) = s x * p x • s y) →
    (∀ x, p x = 1 → ∃ t, r x = P.i t ∧ s x = P.j t) →
      (∃! a, P.IsParameter p r s a) ∧ ∀ a, P.IsParameter p r s a →
      Continuous a ∧ (∀ w v, a (w * v) = a w * P.quotient.action w (a v)) ∧
      ∀ r' s' a', P.IsParameter p r' s' a' → ∀ x h g ν,
        r' x = (ν / P.i h) * r x → s' x = (1 / P.j g) * s x →
        a' (p x) = P.quotient.proj (ν⁻¹, P.j (h / g)) * a (p x)

end Langlands.Endoscopy.TwistedTransferFactor
