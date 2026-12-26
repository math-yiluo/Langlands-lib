import Langlands.Endoscopy.MW.Triplet
import Langlands.Endoscopy.MW.PointedSpaceProof
import Langlands.Endoscopy.MW.PinnedTwistProof
import Langlands.Endoscopy.MW.CentralClassProof

/-! # Central multipliers in the L-group of a triplet -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer SemidirectProduct

attribute [local instance] geometricAffine

namespace Triplet
section Multiplier
variable {H Z W : Type*} [Group H] [CommGroup Z] [Group W]
  (i : Z →* H) (π : H →* W) (s : W →* MulAut Z)
  (hc : ∀ x z, x * i z = i (s (π x) z) * x)
  (hi : ∀ z, π (i z) = 1)

include hc hi in
private lemma automorphism (a : W → Z) (ha : ∀ u v, a (u * v) = a u * s u (a v)) :
    ∃ A : MulAut H, (∀ x, A x = i (a (π x)) * x) ∧ ∀ x, π x = 1 → A x = x := by
  have ha1 : a 1 = 1 := by
    have h := ha 1 1
    rw [one_mul, map_one, MulAut.one_apply] at h
    exact mul_left_cancel (h.symm.trans (mul_one (a 1)).symm)
  let A : MulAut H := {
    toFun x := i (a (π x)) * x
    invFun x := (i (a (π x)))⁻¹ * x
    left_inv x := by dsimp only; rw [map_mul π, hi, one_mul, inv_mul_cancel_left]
    right_inv x := by dsimp only; rw [map_mul π, map_inv π, hi, inv_one, one_mul, mul_inv_cancel_left]
    map_mul' x y := by
      rw [map_mul π, ha, map_mul i, mul_assoc (i (a (π x))) x, ← mul_assoc x, hc x]
      simp only [mul_assoc] }
  refine ⟨A, fun _ => rfl, fun x hx => ?_⟩
  change i (a (π x)) * x = x
  rw [hx, ha1, map_one, one_mul]

include hc in
private lemma inner_iff (hi' : Function.Injective i) (hp : Function.Surjective π)
    (a b : W → Z) (z : Z) :
    (∀ w, b w = a w * (z * s w z⁻¹)) ↔
    ∀ x, i (b (π x)) * x = i z * (i (a (π x)) * x) * (i z)⁻¹ := by
  refine (hp.forall (p := fun w => b w = a w * (z * s w z⁻¹))).trans ?_
  refine forall_congr' fun x => ?_
  rw [← map_inv, mul_assoc (i z), mul_assoc (i (a (π x))), hc x, ← mul_assoc (i z),
    ← mul_assoc (i z * _),
    mul_right_cancel_iff, ← map_mul, ← map_mul, hi'.eq_iff, mul_comm z (a (π x)), mul_assoc]

end Multiplier

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

omit [LocallyOfFiniteType G.X.hom] in
lemma central (z : dualCentre (pinningDatum d)) (g : DualPoints d) :
    Commute (centralPoint d z) g := by
  have h := (dualCentreSections (pinningDatum d) z).property _ (𝟙 _) g
  rw [Category.id_comp] at h
  exact h

lemma act (w : W) (z : dualCentre (pinningDatum d)) :
    dualWeilAction d ρ.toMonoidHom w (centralPoint d z) =
      centralPoint d (weilCentreAction d ρ w z) :=
  dualPointAction_section (pinningDatum d) (pinningStar d (ρ w)) z.val

/-- Central points embedded in the L-group. -/
def embedCentre : dualCentre (pinningDatum d) →* LGroup d ρ.toMonoidHom :=
  inl.comp (centralPoint d)

lemma embedCentre_injective : Function.Injective (embedCentre d ρ) :=
  inl_injective.comp ((dualSection_injective (pinningDatum d)).comp Subtype.val_injective)

lemma conjugate (x : LGroup d ρ.toMonoidHom) (z : dualCentre (pinningDatum d)) :
    x * embedCentre d ρ z = embedCentre d ρ (weilCentreAction d ρ (rightHom x) z) * x := by
  apply SemidirectProduct.ext
  · change x.left * dualWeilAction d ρ.toMonoidHom x.right (centralPoint d z) =
      centralPoint d (weilCentreAction d ρ x.right z) * dualWeilAction d ρ.toMonoidHom 1 x.left
    rw [act, map_one, MulAut.one_apply]
    exact (central d _ _).symm.eq
  · change x.right * 1 = 1 * x.right
    rw [mul_one, one_mul]

lemma shift_aut (a : WeilCocycles d ρ) : ∃ A : MulAut (LGroup d ρ.toMonoidHom),
    (∀ x, A x = shift d ρ a x) ∧ (∀ g, A (inl g) = inl g) := by
  obtain ⟨A, hA, hf⟩ := automorphism (embedCentre d ρ) rightHom (weilCentreAction d ρ)
    (conjugate d ρ) (fun _ => rightHom_inl _) a.val a.property.2
  exact ⟨A, hA, fun g => hf _ (rightHom_inl g)⟩

lemma shift_iff (a b : WeilCocycles d ρ) : centralClass _ _ a = centralClass _ _ b ↔
    ∃ z : dualCentre (pinningDatum d), ∀ x,
      shift d ρ b x = inl (centralPoint d z) * shift d ρ a x * (inl (centralPoint d z))⁻¹ := by
  rw [centralClass_eq_iff]
  exact exists_congr fun z => inner_iff (embedCentre d ρ) rightHom (weilCentreAction d ρ)
    (conjugate d ρ) (embedCentre_injective d ρ) rightHom_surjective a.val b.val z

end Triplet

set_option maxHeartbeats 800000 in
theorem triplet_spec : TripletStatement := by
  intro F _ _ G _ _ hG d W _ _ ρ
  refine ⟨fun θ h a => ⟨⟨hG, θ, (pinnedTwist.finiteOrder d θ).mp h, a⟩, rfl, rfl⟩,
    ?_, ?_, Triplet.shift_aut d ρ, Triplet.shift_iff d ρ⟩
  · refine ⟨⟨hG, Iso.refl G, ⟨1, by decide, by rw [pow_one, pinnedTwist.ordinary]⟩, 1⟩,
      rfl, rfl, map_one (centralClass _ _), ?_⟩
    exact (pointedSpace G (Iso.refl G) 1).2.2.2.2.2.2
  · intro T
    refine ⟨(pinnedTwist.finiteOrder d T.θ).mpr T.finite, QuotientGroup.mk'_surjective _ T.a,
      ?_, OriginChange.obstruction T.θ⟩
    intro b
    have he := pinnedTwist.changeOrigin d T.θ b
    refine ⟨⟨hG, adjointAt T.θ b, by rw [he]; exact T.finite, T.a⟩, rfl, rfl, he, ?_, ?_⟩
    · change dualSchemeTwist d (adjointAt T.θ b) = dualSchemeTwist d T.θ
      unfold dualSchemeTwist
      rw [he]
    · intro ω
      exact exists_congr fun z => and_congr_left' (OriginChange.fixedCentral T.θ b z)

end Langlands.Endoscopy.MW
