import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.GroupScheme.SchemeAction

/-! # Parameterized translations and their graph automorphisms -/

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme (SchemeAction schemeActionOfPointLaws)

universe u

noncomputable section
namespace Langlands.AlgebraicGeometry.RelativeLift

variable {X : Scheme.{u}} {W : GroupScheme X} {U V Z R : Over X}

/-- A natural family of bijections on the points of `Z`, parametrized by `U`. -/
structure Translations (U Z : Over X) where
  act {R : Over X} : (R ⟶ U) → (R ⟶ Z) → (R ⟶ Z)
  natural {R T : Over X} (b : T ⟶ R) (w : R ⟶ U) (z : R ⟶ Z) :
    b ≫ act w z = act (b ≫ w) (b ≫ z)
  bij {R : Over X} (w : R ⟶ U) : Function.Bijective (act w)

namespace Translations

variable (F : Translations U Z)

/-- The automorphism `(w,z) ↦ (w,F(w,z))`. -/
def shearHom : U ⊗ Z ⟶ U ⊗ Z := lift (fst U Z) (F.act (fst U Z) (snd U Z))

lemma comp_shearHom (p : R ⟶ U ⊗ Z) :
    p ≫ F.shearHom = lift (p ≫ fst U Z) (F.act (p ≫ fst U Z) (p ≫ snd U Z)) := by
  rw [shearHom, comp_lift, F.natural]

@[reassoc (attr := simp)] lemma lift_shearHom (u : R ⟶ U) (z : R ⟶ Z) :
    lift u z ≫ F.shearHom = lift u (F.act u z) := by rw [comp_shearHom, lift_fst, lift_snd]

instance : IsIso F.shearHom := by
  rw [isIso_iff_yoneda_map_bijective]
  intro R
  constructor
  · intro p q e
    change p ≫ F.shearHom = q ≫ F.shearHom at e
    rw [comp_shearHom, comp_shearHom] at e
    have hu := congrArg (· ≫ fst U Z) e
    have hz := congrArg (· ≫ snd U Z) e
    simp only [lift_fst] at hu
    simp only [lift_snd, hu] at hz
    exact CartesianMonoidalCategory.hom_ext p q hu ((F.bij _).1 hz)
  · intro p
    obtain ⟨z, hz⟩ := (F.bij (p ≫ fst U Z)).2 (p ≫ snd U Z)
    refine ⟨lift (p ≫ fst U Z) z, ?_⟩
    change lift _ _ ≫ F.shearHom = p
    rw [lift_shearHom, hz, ← comp_lift, lift_fst_snd, Category.comp_id]

abbrev shear : U ⊗ Z ≅ U ⊗ Z := asIso F.shearHom

/-- Extract the family from a product automorphism over its first factor. -/
def ofShear (f : U ⊗ Z ⟶ U ⊗ Z) [IsIso f] (h : f ≫ fst U Z = fst U Z) :
    Translations U Z where
  act w z := lift w z ≫ f ≫ snd U Z
  natural b w z := by rw [← Category.assoc, comp_lift]
  bij {R} w := by
    constructor
    · intro z z' e
      have he : lift w z ≫ f = lift w z' ≫ f := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, h, lift_fst, lift_fst]
        · simpa only [Category.assoc] using e
      rw [cancel_mono] at he
      simpa only [lift_snd] using congrArg (· ≫ snd U Z) he
    · intro z
      obtain ⟨p, hp⟩ := ((isIso_iff_yoneda_map_bijective f).mp inferInstance R).2 (lift w z)
      change p ≫ f = lift w z at hp
      have hw : p ≫ fst U Z = w := by
        rw [← h, ← Category.assoc, hp, lift_fst]
      refine ⟨p ≫ snd U Z, ?_⟩
      change lift w (p ≫ snd U Z) ≫ f ≫ snd U Z = z
      rw [← hw, ← comp_lift, lift_fst_snd, Category.comp_id, ← Category.assoc, hp, lift_snd]

lemma ofShear_lift (f : U ⊗ Z ⟶ U ⊗ Z) [IsIso f] (h : f ≫ fst U Z = fst U Z)
    (w : R ⟶ U) (z : R ⟶ Z) : lift w ((ofShear f h).act w z) = lift w z ≫ f := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, h, lift_fst]
  · rw [lift_snd, Category.assoc]; rfl

/-- Restrict the parameters along `k`. -/
def restrict (k : V ⟶ U) : Translations V Z where
  act w z := F.act (w ≫ k) z
  natural b w z := by rw [F.natural, Category.assoc]
  bij w := F.bij _

/-- Apply first `G`, then `F`, at a common parameter. -/
def after (G : Translations U Z) : Translations U Z where
  act w z := F.act w (G.act w z)
  natural b w z := by rw [F.natural, G.natural]
  bij w := (F.bij w).comp (G.bij w)

/-- The translations of a group action are bijective by the inverse law. -/
def ofAction (ρ : SchemeAction W Z) : Translations W.X Z where
  act := ρ.act
  natural := ρ.naturality
  bij {R} w := by
    have l : Function.LeftInverse (ρ.act w⁻¹) (ρ.act w) := fun z => by
      rw [← ρ.act_mul, inv_mul_cancel, ρ.act_one]
    have r : Function.RightInverse (ρ.act w⁻¹) (ρ.act w) := fun z => by
      rw [← ρ.act_mul, mul_inv_cancel, ρ.act_one]
    exact ⟨l.injective, r.surjective⟩

variable (G : Translations W.X Z)

lemma action_on_points (w : R ⟶ W.X) (z : R ⟶ Z) :
    lift w z ≫ G.act (fst W.X Z) (snd W.X Z) = G.act w z := by
  rw [G.natural, lift_fst, lift_snd]

/-- Multiplicativity of a family of bijections suffices for the action laws. -/
@[instance_reducible] def action (hmul : ∀ {R : Over X} (w w' : R ⟶ W.X) (z : R ⟶ Z),
    G.act (w * w') z = G.act w (G.act w' z)) : SchemeAction W Z :=
  schemeActionOfPointLaws (G.act (fst W.X Z) (snd W.X Z)) (by
    intro R z
    rw [action_on_points]
    apply (G.bij (1 : R ⟶ W.X)).1
    rw [← hmul, one_mul]) (by
    intro R w w' z
    rw [action_on_points, action_on_points, action_on_points, hmul])

@[simp] lemma action_act (hmul : ∀ {R : Over X} (w w' : R ⟶ W.X) (z : R ⟶ Z),
    G.act (w * w') z = G.act w (G.act w' z)) (w : R ⟶ W.X) (z : R ⟶ Z) :
    (G.action hmul).act w z = G.act w z := G.action_on_points w z

end Translations
end Langlands.AlgebraicGeometry.RelativeLift
