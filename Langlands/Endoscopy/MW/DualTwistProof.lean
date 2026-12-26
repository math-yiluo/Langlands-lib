import Langlands.Endoscopy.MW.DualTwist
import Langlands.Endoscopy.MW.PinnedTwistProof

/-! # Extension of the dual twist over the Weil group -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer Multiplicative SemidirectProduct

attribute [local instance] geometricAffine

namespace DualTwist

section Transport
variable {H : Type*} [Group H] (A : MulAut H)

private lemma ad (x z : H) :
    (TwistedSpace.ofAut A).ad x z = x * A z * x⁻¹ := by
  apply ((TwistedSpace.ofAut A).chart x).injective
  change (TwistedSpace.ofAut A).chart x (((TwistedSpace.ofAut A).chart x).symm (x * A z)) = _
  rw [Equiv.apply_symm_apply]
  exact (inv_mul_cancel_right (x * A z) x).symm

private lemma transported (y z : H) :
    (TwistedSpace.ofAut A).ad (y * (A y)⁻¹) z = y * A (y⁻¹ * z * y) * y⁻¹ := by
  rw [ad, map_mul, map_mul, map_inv, mul_inv_rev, inv_inv]
  simp only [mul_assoc]

private lemma transported_fixed (y z : H) (hz : A z = z) :
    (TwistedSpace.ofAut A).ad (y * (A y)⁻¹) (y * z * y⁻¹) = y * z * y⁻¹ := by
  rw [transported, show y⁻¹ * (y * z * y⁻¹) * y = z by group, hz]

end Transport

section Coordinates
variable {N W : Type} [Group N] [Group W] {φ : W →* MulAut N}

private lemma coordinates (x : SemidirectProduct N W φ) (y : N) :
    x = inl (x.left * φ x.right y * y⁻¹) * (inl y * inr x.right * (inl y)⁻¹) := by
  rw [map_mul, map_mul, map_inv, inl_aut, map_inv inr]
  conv_lhs => rw [← inl_left_mul_inr_right x]
  group

end Coordinates

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G)
  {W : Type} [Group W] (ρ : W →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

lemma commute (w : W) : Commute (dualPointTwist d θ) (dualWeilAction d ρ w) :=
  (pinnedTwist.star d θ (ρ w)).inv_left.map (dualPointAction (pinningDatum d))

/-- The automorphism acting by the twist on the dual factor alone. -/
def extension : MulAut (LGroup d ρ) :=
  SemidirectProduct.congr (dualPointTwist d θ) (MulEquiv.refl W) (fun w => (commute d θ ρ w).eq)

lemma extendsTwist : ExtendsTwist d ρ θ (extension d θ ρ) := by
  refine ⟨fun _ => rfl, fun w => ?_⟩
  change (⟨dualPointTwist d θ 1, w⟩ : LGroup d ρ) = _
  rw [map_one]
  rfl

lemma eval (A : MulAut (LGroup d ρ)) (h : ExtendsTwist d ρ θ A) (x : LGroup d ρ) :
    A x = ⟨dualPointTwist d θ x.left, x.right⟩ := by
  conv_lhs => rw [← inl_left_mul_inr_right x, map_mul, h.1, h.2]
  exact (mk_eq_inl_mul_inr _ _).symm

lemma unique : ∃! A : MulAut (LGroup d ρ), ExtendsTwist d ρ θ A := by
  refine ⟨extension d θ ρ, extendsTwist d θ ρ, fun A h => ?_⟩
  exact MulEquiv.ext (eval d θ ρ A h)

lemma fixes (A : MulAut (LGroup d ρ)) (h : ExtendsTwist d ρ θ A) (y : DualPoints d) (w : W) :
    (TwistedSpace.ofAut A).ad (twistAt d ρ A y) (weilSectionAt d ρ y w) =
      weilSectionAt d ρ y w := by
  exact transported_fixed A (inl y) (inr w) (h.2 w)

lemma onDual (A : MulAut (LGroup d ρ)) (h : ExtendsTwist d ρ θ A) (y g : DualPoints d) :
    (TwistedSpace.ofAut A).ad (twistAt d ρ A y) (inl g) =
      inl (y * dualPointTwist d θ (y⁻¹ * g * y) * y⁻¹) := by
  rw [twistAt, transported, ← map_inv, ← map_mul, ← map_mul, h.1, map_mul inl, map_mul inl]

end DualTwist

open DualTwist

set_option maxHeartbeats 800000 in
theorem dualTwist_spec : DualTwistStatement := by
  intro F _ G _ _ d θ W _ ρ
  let L : d.toSplitPinning.basedRootDatumAut →* Aut (DualGroup d) := dualPinnedAction (pinningDatum d)
  refine ⟨(splitPinning (dualDatum (pinningDatum d)) ℂ).isConnectedReductive,
    ?_, ?_, ?_, ?_, ?_, DualTwist.commute d θ ρ, DualTwist.unique d θ ρ, ?_⟩
  · intro φ
    change L (pinnedTwist d (θ ≪≫ φ))⁻¹ = L (pinnedTwist d θ)⁻¹ * L (pinnedTwist d φ)⁻¹
    rw [pinnedTwist.comp, mul_inv_rev, map_mul]
  · change L (pinnedTwist d (Iso.refl G))⁻¹ = 1
    rw [pinnedTwist.ordinary, inv_one, map_one]
  · intro b
    unfold dualSchemeTwist
    rw [pinnedTwist.changeOrigin]
  · intro h
    obtain ⟨n, hn, he⟩ := (pinnedTwist.finiteOrder d θ).mp h
    refine ⟨n, hn, ?_⟩
    change L (pinnedTwist d θ)⁻¹ ^ n = 1
    rw [← map_pow, inv_pow, he, inv_one, map_one]
  · intro κ
    refine ⟨dualAction (pinningDatum d) ((pinnedTwist d θ)⁻¹).val κ,
      dualPointAction_section (pinningDatum d) (pinnedTwist d θ)⁻¹ κ, fun _ => rfl⟩
  · intro A h
    refine ⟨DualTwist.eval d θ ρ A h, ?_, fun y =>
      ⟨fun x => DualTwist.coordinates x y, DualTwist.fixes d θ ρ A h y,
        DualTwist.onDual d θ ρ A h y⟩⟩
    intro g k
    change inl g * A (inl k) = inl (g * dualPointTwist d θ k)
    rw [h.1, map_mul]

end Langlands.Endoscopy.MW
