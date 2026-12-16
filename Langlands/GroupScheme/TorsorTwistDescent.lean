import Langlands.GroupScheme.TorsorProduct

/-! # Descent with parameters and the residual action on a twist -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S}

section Maps

variable {P Q : FppfTorsor G} (a : P.EquivariantMap Q.X)

theorem EquivariantMap.cancel {T : Over S} {p p' : T ⟶ P.X}
    (he : p ≫ a.hom = p' ≫ a.hom) : p = p' := by
  obtain ⟨g, hg, _⟩ := P.simplyTransitive p p'
  have hh : g = 1 := (Q.simplyTransitive (p ≫ a.hom) (p' ≫ a.hom)).unique
    (by rw [← a.equivariant, hg]) (by rw [one_smul, he])
  rwa [hh, one_smul] at hg

/-- Any equivariant map between two torsors under the same group is invertible. -/
theorem EquivariantMap.isIso : IsIso a.hom := by
  let p := fst P.X Q.X
  let z := snd P.X Q.X
  let d := torsorDiff Q.isIso_leftSMul (p ≫ a.hom) z
  let r := d • p
  have hr : r ≫ a.hom = z := (a.equivariant d p).trans (torsorDiff_smul _ _ _)
  have : EffectiveEpi z.left := by
    change EffectiveEpi (Limits.pullback.snd P.X.hom Q.X.hom)
    infer_instance
  obtain ⟨b, hb⟩ := CocycleTorsor.exists_desc z r (by
    intro T x y he
    apply a.cancel
    rw [Category.assoc, Category.assoc, hr, he])
  have hba : b ≫ a.hom = 𝟙 _ := by
    apply CocycleTorsor.hom_ext_of_effectiveEpi z
    rw [← Category.assoc, hb, hr, Category.comp_id]
  exact ⟨b, a.cancel (by rw [Category.assoc, hba, Category.comp_id, Category.id_comp]), hba⟩

/-- Regard a map between torsors as an arrow of the torsor groupoid. -/
def EquivariantMap.toHom : P ⟶ Q where
  iso := by have := a.isIso; exact asIso a.hom
  equivariant := a.equivariant

@[simp] lemma EquivariantMap.toHom_hom : a.toHom.iso.hom = a.hom := rfl

end Maps

namespace IsTwist

variable {P : FppfTorsor H} {Y Z : Over S} [ModObj H.X Y] {q : P.X ⊗ Y ⟶ Z}
  (D : IsTwist P q)

include D

set_option backward.isDefEq.respectTransparency false in
theorem effectiveEpi_param (W : Over S) : EffectiveEpi (𝟙 W ⊗ₘ q).left := by
  let prop : MorphismProperty Scheme.{u} :=
    @Flat ⊓ (@LocallyOfFinitePresentation ⊓ @Surjective)
  have hp : prop (𝟙 W ⊗ₘ q).left :=
    MorphismProperty.pullbackMap (P := prop)
      ⟨inferInstance, inferInstance, inferInstance⟩
      D.fppf (Over.w (𝟙 W)).symm (Over.w q).symm
  have : Flat (𝟙 W ⊗ₘ q).left := hp.1
  have : LocallyOfFinitePresentation (𝟙 W ⊗ₘ q).left := hp.2.1
  have : Surjective (𝟙 W ⊗ₘ q).left := hp.2.2
  infer_instance

/-- Descend an invariant family given by a natural formula on representatives. -/
theorem exists_param (W V : Over S)
    (a : ∀ {U : Over S}, (U ⟶ W) → (U ⟶ P.X) → (U ⟶ Y) → (U ⟶ V))
    (hn : ∀ {T U : Over S} (t : T ⟶ U) (w : U ⟶ W) (p : U ⟶ P.X) (y : U ⟶ Y),
      t ≫ a w p y = a (t ≫ w) (t ≫ p) (t ≫ y))
    (hi : ∀ {U : Over S} (w : U ⟶ W) (h : U ⟶ H.X) (p : U ⟶ P.X) (y : U ⟶ Y),
      a w (h • p) (h • y) = a w p y) :
    ∃ b : W ⊗ Z ⟶ V, ∀ {U : Over S} (w : U ⟶ W) (p : U ⟶ P.X) (y : U ⟶ Y),
      lift w (lift p y ≫ q) ≫ b = a w p y := by
  let c := a (fst W (P.X ⊗ Y)) (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)
  have hc {U : Over S} (t : U ⟶ W ⊗ (P.X ⊗ Y)) :
      t ≫ c = a (t ≫ fst _ _) (t ≫ snd _ _ ≫ fst _ _) (t ≫ snd _ _ ≫ snd _ _) :=
    hn _ _ _ _
  have := D.effectiveEpi_param W
  obtain ⟨b, hb⟩ := CocycleTorsor.exists_desc (𝟙 W ⊗ₘ q) c (by
    intro U x y he
    have hw := congrArg (fun f => f ≫ fst W Z) he
    have hz := congrArg (fun f => f ≫ snd W Z) he
    simp only [Category.assoc, tensorHom_fst, tensorHom_snd, Category.comp_id] at hw hz
    have eta (t : U ⟶ W ⊗ (P.X ⊗ Y)) :
        lift (t ≫ snd _ _ ≫ fst _ _) (t ≫ snd _ _ ≫ snd _ _) = t ≫ snd _ _ := by
      rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
    obtain ⟨h, ⟨hp, hy⟩, _⟩ := (D.fiber_iff (x ≫ snd _ _ ≫ fst _ _) (y ≫ snd _ _ ≫ fst _ _)
      (x ≫ snd _ _ ≫ snd _ _) (y ≫ snd _ _ ≫ snd _ _)).mp (by
        rw [eta, eta, Category.assoc, Category.assoc, hz])
    rw [hc, hc, hw, ← hp, ← hy, hi])
  refine ⟨b, ?_⟩
  intro U w p y
  have he := congrArg (fun f => lift w (lift p y) ≫ f) hb
  simpa only [lift_map_assoc, Category.comp_id, hc, lift_fst, lift_snd_assoc, lift_snd] using he

end IsTwist

namespace TwistedTorsor

variable {P : FppfTorsor H} {R : FppfTorsor G} [ModObj H.X R.X]
  [IsCommMonObj H.X] (D : TwistedTorsor P R)

private theorem exists_residual : ∃ b : H.X ⊗ D.Q.X ⟶ D.Q.X,
    ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
      lift h (lift p r ≫ D.q) ≫ b = lift p (h • r) ≫ D.q := by
  apply D.isTwist.exists_param H.X D.Q.X (fun h p r => lift p (h • r) ≫ D.q)
  · intro T U t h p r
    rw [comp_lift_assoc, ModObj.comp_smul]
  · intro T h k p r
    rw [← mul_smul, mul_comm, mul_smul, D.invariant]

private def residual : H.X ⊗ D.Q.X ⟶ D.Q.X := D.exists_residual.choose

private lemma residual_lift {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X) :
    lift h (lift p r ≫ D.q) ≫ D.residual = lift p (h • r) ≫ D.q :=
  D.exists_residual.choose_spec h p r

/-- The second factor's action descends through the diagonal action for a commutative
twisting group. -/
@[instance_reducible] def residualAction : ModObj H.X D.Q.X :=
  schemeActionOfPointLaws (H := H) D.residual (by
    intro T z
    apply D.isTwist.local_lift_ext z
    intro U t p r he
    rw [comp_lift_assoc, MonObj.comp_one, ← he, D.residual_lift, one_smul]) (by
    intro T h k z
    apply D.isTwist.local_lift_ext z
    intro U t p r he
    rw [comp_lift_assoc, comp_lift_assoc, comp_lift_assoc, MonObj.comp_mul, ← he,
      D.residual_lift, D.residual_lift, D.residual_lift, mul_smul])

lemma residual_smul {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X) :
    letI := D.residualAction
    h • (lift p r ≫ D.q) = lift p (h • r) ≫ D.q :=
  D.residual_lift h p r

theorem residual_commute
    (hc : ∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (r : T ⟶ R.X),
      h • (g • r) = g • (h • r))
    {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (z : T ⟶ D.Q.X) :
    letI := D.residualAction
    h • (g • z) = g • (h • z) := by
  apply D.isTwist.local_lift_ext z
  intro U t p r he
  simp only [ModObj.comp_smul, ← he, ← D.equivariant, D.residual_smul, hc]

theorem residual_fixed {V : Over S} [ModObj G.X V] (a : R.EquivariantMap V)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom)
    {T : Over S} (h : T ⟶ H.X) (z : T ⟶ D.Q.X) :
    letI := D.residualAction
    (h • z) ≫ (D.descend a hi).hom = z ≫ (D.descend a hi).hom := by
  let _ := D.residualAction
  apply D.isTwist.local_lift_ext z
  intro U t p r he
  rw [← Category.assoc, ← Category.assoc, ModObj.comp_smul, ← he, D.residual_smul,
    D.lift_descend, D.lift_descend, hi]

end TwistedTorsor

namespace ContractedProduct

variable {P P' : FppfTorsor H} [IsCommMonObj H.X] (D : ContractedProduct P P')

/-- Descend a balanced map with an arbitrary parameter. -/
theorem exists_param (W V : Over S)
    (a : ∀ {U : Over S}, (U ⟶ W) → (U ⟶ P.X) → (U ⟶ P'.X) → (U ⟶ V))
    (hn : ∀ {T U : Over S} (t : T ⟶ U) (w : U ⟶ W) (p : U ⟶ P.X) (p' : U ⟶ P'.X),
      t ≫ a w p p' = a (t ≫ w) (t ≫ p) (t ≫ p'))
    (hb : ∀ {U : Over S} (w : U ⟶ W) (h : U ⟶ H.X) (p : U ⟶ P.X) (p' : U ⟶ P'.X),
      a w (h • p) p' = a w p (h • p')) :
    ∃ b : W ⊗ D.Q.X ⟶ V, ∀ {U : Over S} (w : U ⟶ W) (p : U ⟶ P.X) (p' : U ⟶ P'.X),
      lift w (lift p p' ≫ D.q) ≫ b = a w p p' := by
  apply @IsTwist.exists_param S H P P'.X D.Q.X P'.inverseAction D.q D.isTwist W V a hn
  intro U w h p p'
  rw [inverseAction_smul, hb, smul_inv_smul]

end ContractedProduct

end Langlands.GroupScheme.FppfTorsor
