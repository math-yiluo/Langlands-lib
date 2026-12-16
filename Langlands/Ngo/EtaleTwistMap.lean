import Langlands.Ngo.EtaleTwist

/-! # Descent of equivariant maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo

universe u v

/-- Descent of a morphism equivariant for the left actions. -/
def TwistMapStatement : Prop :=
  ∀ {X : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor X D}
    {Y Z : Over X} {a : D →* Aut Y} {b : D →* Aut Z}
    (B : TwistedSpace ρ a) (C : TwistedSpace ρ b) (p : Y ⟶ Z),
    (∀ d, (a d).asIso.hom ≫ p = p ≫ (b d).asIso.hom) → ∃! q, B.IsTwistOf C p q

namespace TwistedSpace

variable {X : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor X D}
  {Y Z V : Over X} {a : D →* Aut Y} {b : D →* Aut Z} {c : D →* Aut V}
  {B : TwistedSpace ρ a} {C : TwistedSpace ρ b} {E : TwistedSpace ρ c}

theorem IsTwistOf.id (B : TwistedSpace ρ a) : B.IsTwistOf B (𝟙 _) (𝟙 _) := by
  intro T s x
  simp

theorem IsTwistOf.comp {p : Y ⟶ Z} {p' : Z ⟶ V}
    {q : B.bundle ⟶ C.bundle} {q' : C.bundle ⟶ E.bundle}
    (h : B.IsTwistOf C p q) (h' : C.IsTwistOf E p' q') :
    B.IsTwistOf E (p ≫ p') (q ≫ q') := by
  intro T s x
  rw [← Category.assoc, h, h', Category.assoc]

/-- The only possible value of a descended map, in a given frame. -/
def mapInFrame (B : TwistedSpace ρ a) (C : TwistedSpace ρ b)
    (p : Y ⟶ Z) {T : Over X} (s : ρ.F.obj (op T)) (x : T ⟶ B.bundle) : T ⟶ C.bundle :=
  C.chart s ((B.chart s).symm x ≫ p)

lemma mapInFrame_natural (p : Y ⟶ Z) {U T : Over X} (f : U ⟶ T) (s : ρ.F.obj (op T))
    (x : T ⟶ B.bundle) :
    B.mapInFrame C p (ρ.F.map f.op s) (f ≫ x) = f ≫ B.mapInFrame C p s x := by
  obtain ⟨y, rfl⟩ := (B.chart s).surjective x
  simp only [mapInFrame, ← B.naturality, Equiv.symm_apply_apply, Category.assoc, C.naturality]

/-- Equivariance removes the dependence on a constant change of frame. -/
lemma mapInFrame_change (p : Y ⟶ Z) (h : ∀ d, (a d).asIso.hom ≫ p = p ≫ (b d).asIso.hom)
    {T : Over X} (s : ρ.F.obj (op T)) (d : D) (x : T ⟶ B.bundle) :
    B.mapInFrame C p (ρ.act s (LocallyConstant.const T.left d)) x = B.mapInFrame C p s x := by
  obtain ⟨y, rfl⟩ := (B.chart (ρ.act s (LocallyConstant.const T.left d))).surjective x
  simp only [mapInFrame, Equiv.symm_apply_apply]
  simp only [Equiv.symm_apply_apply, C.changeFrame, B.changeFrame,
    Category.assoc, h]

/-- Given descent of morphisms, twists of the same action are canonically isomorphic. -/
def comparison (H : TwistMapStatement.{u,v}) (B C : TwistedSpace ρ a) : B.bundle ≅ C.bundle :=
  let h (B C : TwistedSpace ρ a) := H B C (𝟙 Y) (by simp)
  { hom := (h B C).choose
    inv := (h C B).choose
    hom_inv_id := by
      apply (h B B).unique _ (IsTwistOf.id B)
      intro U s x
      rw [← Category.assoc, (h B C).choose_spec.1, (h C B).choose_spec.1, Category.comp_id]
    inv_hom_id := by
      apply (h C C).unique _ (IsTwistOf.id C)
      intro U s x
      rw [← Category.assoc, (h C B).choose_spec.1, (h B C).choose_spec.1, Category.comp_id] }

theorem comparison_apply (H : TwistMapStatement.{u,v}) (B C : TwistedSpace ρ a)
    {T : Over X} (s : ρ.F.obj (op T)) (x : T ⟶ Y) :
    B.chart s x ≫ (comparison H B C).hom = C.chart s x := by
  simpa only [Category.comp_id, comparison] using (H B C (𝟙 Y) (by simp)).choose_spec.1 s x

end TwistedSpace

end Langlands.Ngo
