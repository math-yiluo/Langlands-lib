import Langlands.Ngo.Hitchin.ReductionLifting.Transitions

/-! # Correcting a comparison of two lifted cocycles -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.ReductionLifting.Cover

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U W Z : Over S} {J K : GroupScheme S} (a : U ⟶ W)

/-- A comparison of two cocycles for left actions. -/
def Intertwines (g h : Pair a ⟶ J.X) (x : U ⟶ J.X) : Prop :=
  ∀ ⦃Z : Over S⦄ (u v : Z ⟶ U) (huv : u ≫ a = v ≫ a),
    (u ≫ x) * (pair a u v huv ≫ h) = (pair a u v huv ≫ g) * (v ≫ x)

variable (i : J ⟶ K) (g h : Pair a ⟶ J.X) (e : U ⟶ J.X)

private def leftSide : Operation (Pair a) J.X (J.X ⊗ K.X) where
  eval t x _ _ := lift (x * (t ≫ h)) (x ≫ i.hom.hom)
  natural _ _ _ _ _ := by simp only [comp_lift, MonObj.comp_mul, Category.assoc]

private def rightSide : Operation (Pair a) J.X (J.X ⊗ K.X) where
  eval t _ y _ := lift ((t ≫ g) * y) (t ≫ p₁ a ≫ e ≫ i.hom.hom)
  natural _ _ _ _ _ := by simp only [comp_lift, MonObj.comp_mul, Category.assoc]

private lemma comparison_of_eq (x : U ⟶ J.X)
    (H : ∀ {Z : Over S} (t : Z ⟶ Pair a),
      (leftSide a i h).eval t (t ≫ p₁ a ≫ x) (t ≫ p₂ a ≫ x) (t ≫ p₁ a ≫ x) =
      (rightSide a i g e).eval t (t ≫ p₁ a ≫ x) (t ≫ p₂ a ≫ x) (t ≫ p₁ a ≫ x)) :
    Intertwines a g h x ∧ x ≫ i.hom.hom = e ≫ i.hom.hom := by
  constructor
  · intro Z u v huv
    have hh := congrArg (· ≫ fst _ _) (H (pair a u v huv))
    simpa only [leftSide, rightSide, lift_fst, pair, p₁, p₂, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc] using hh
  · have hh := congrArg (· ≫ snd _ _) (H (pair a (𝟙 U) (𝟙 U) rfl))
    simpa only [leftSide, rightSide, lift_snd, pair, p₁, pullback.lift_fst_assoc,
      Category.id_comp] using hh

private def transport : Pair a ⟶ J.X := (g * (p₂ a ≫ e)) * h⁻¹

private lemma transport_val (u v : Z ⟶ U) (huv : u ≫ a = v ≫ a) :
    pair a u v huv ≫ transport a g h e =
      ((pair a u v huv ≫ g) * (v ≫ e)) * (pair a u v huv ≫ h)⁻¹ := by
  simp only [transport, MonObj.comp_mul, GrpObj.comp_inv, pair, p₂, pullback.lift_snd_assoc]

private lemma transport_image
    (hi : Intertwines a (g ≫ i.hom.hom) (h ≫ i.hom.hom) (e ≫ i.hom.hom)) :
    transport a g h e ≫ i.hom.hom = p₁ a ≫ e ≫ i.hom.hom := by
  have he := hi (p₁ a) (p₂ a) (p₂_base a).symm
  have h₀ : pair a (p₁ a) (p₂ a) (p₂_base a).symm = 𝟙 (Pair a) := by
    apply pullback.hom_ext <;> simp only [pair, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
  rw [h₀, Category.id_comp, Category.id_comp] at he
  rw [transport, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
    ← he, mul_inv_cancel_right]

private lemma transport_rel (hg : Cocycle a g) (hh : Cocycle a h) (u v c : Z ⟶ U)
    (huv : u ≫ a = v ≫ a) (hvc : v ≫ a = c ≫ a) :
    (pair a u c (huv.trans hvc) ≫ transport a g h e) * (pair a u v huv ≫ h) =
      (pair a u v huv ≫ g) * (pair a v c hvc ≫ transport a g h e) := by
  rw [transport_val, transport_val, ← hg u v c huv hvc, ← hh u v c huv hvc]
  group

private lemma transport_eq (hg : Cocycle a g) (hh : Cocycle a h)
    (hi : Intertwines a (g ≫ i.hom.hom) (h ≫ i.hom.hom) (e ≫ i.hom.hom))
    (t : Z ⟶ Pair a) (c : Z ⟶ U) (hc : t ≫ base a = c ≫ a) :
    let u := Operation.extra t c hc (p₁ a) (show p₁ a ≫ a = base a from rfl) ≫ transport a g h e
    let v := Operation.extra t c hc (p₂ a) (p₂_base a) ≫ transport a g h e
    (leftSide a i h).eval t u v u = (rightSide a i g e).eval t u v u := by
  have huv : (t ≫ p₁ a) ≫ a = (t ≫ p₂ a) ≫ a := by rw [Category.assoc t, Category.assoc t, p₂_base]
  have hvc : (t ≫ p₂ a) ≫ a = c ≫ a := by rw [Category.assoc, p₂_base, hc]
  have he := transport_rel a g h e hg hh (t ≫ p₁ a) (t ≫ p₂ a) c huv hvc
  rw [← as_pair a t rfl rfl huv] at he
  dsimp only [leftSide, rightSide]
  refine congrArg₂ (fun x y => lift x y) he ?_
  rw [Category.assoc, transport_image a i g h e hi]
  simp only [Operation.extra, p₁, pullback.lift_fst_assoc, Category.assoc]

/-- Correct a preliminary comparison on an affine flat cover, preserving both
its image under the group homomorphism and its reduction. -/
theorem compare (D : Param.{u}) (s : W.left ⟶ Spec D.C)
    [IsAffine U.left] [IsAffine W.left] [Flat a.left] [Surjective a.left]
    [Smooth J.X.hom] [Smooth K.X.hom] (hg : Cocycle a g) (hh : Cocycle a h)
    (hi : Intertwines a (g ≫ i.hom.hom) (h ≫ i.hom.hom) (e ≫ i.hom.hom))
    (he : ∀ {Z : Over S} (u v : Z ⟶ U) (huv : u ≫ a = v ≫ a), D.Vanishes (v.left ≫ a.left ≫ s) →
      (u ≫ e) * (pair a u v huv ≫ h) = (pair a u v huv ≫ g) * (v ≫ e)) :
    ∃ x : U ⟶ J.X, D.Agree (a.left ≫ s) x e ∧ Intertwines a g h x ∧
      x ≫ i.hom.hom = e ≫ i.hom.hom := by
  have : IsAffine (Pair a).left := Operation.affine_pullback
  have : Smooth (J.X ⊗ K.X).hom := smooth_prod
  have h₀ {Z : Over S} (t : Z ⟶ Pair a) (ht : D.Vanishes (t.left ≫ (p₂ a).left ≫ a.left ≫ s)) :
      (t ≫ p₁ a ≫ e) * (t ≫ h) = (t ≫ g) * (t ≫ p₂ a ≫ e) := by
    have huv : (t ≫ p₁ a) ≫ a = (t ≫ p₂ a) ≫ a := by rw [Category.assoc t, Category.assoc t, p₂_base]
    have he' := he (t ≫ p₁ a) (t ≫ p₂ a) huv (by rw [Over.comp_left, Category.assoc]; exact ht)
    rw [← as_pair a t rfl rfl huv, Category.assoc, Category.assoc] at he'
    exact he'
  obtain ⟨x, hx, hxg⟩ := (leftSide a i h).solve (d := a) D s (rightSide a i g e)
    (p₁ a) (p₂ a) (p₁ a) (show p₁ a ≫ a = base a from rfl) (p₂_base a) rfl e
    (by
      intro Z t ht
      rw [← p₂_base, Over.comp_left, Category.assoc] at ht
      simp only [leftSide, rightSide, h₀ t ht, Category.assoc])
    (transport a g h e) (by
      intro Z t ht
      have ht' : D.Vanishes (t.left ≫ (p₂ a).left ≫ a.left ≫ s) := ht
      rw [transport, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← h₀ t ht', mul_inv_cancel_right])
    (transport_eq a i g h e hg hh hi)
  exact ⟨x, hx, comparison_of_eq a i g h e x hxg⟩

end Langlands.Ngo.Hitchin.ReductionLifting.Cover
