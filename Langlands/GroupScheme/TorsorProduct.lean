import Langlands.GroupScheme.TorsorTwistMap

/-! # Trivializing a twist and multiplying torsors of a commutative group -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S}

namespace IsTwist

variable {P : FppfTorsor H} {Y Z : Over S} [ModObj H.X Y] {q : P.X ⊗ Y ⟶ Z}
  (D : IsTwist P q) (s : 𝟙_ (Over S) ⟶ P.X)

/-- A section of the twisting torsor specializes the trivialization to the base. -/
def sectionIso : Y ≅ Z where
  hom := lift (toUnit Y ≫ s) (𝟙 Y) ≫ q
  inv := (D.pointEquiv (toUnit Z ≫ s)).symm (𝟙 Z)
  hom_inv_id := by
    apply (D.pointEquiv (toUnit Y ≫ s)).injective
    let f := lift (toUnit Y ≫ s) (𝟙 Y) ≫ q
    let i := (D.pointEquiv (toUnit Z ≫ s)).symm (𝟙 Z)
    have hi : lift (toUnit Z ≫ s) i ≫ q = 𝟙 Z :=
      (D.pointEquiv (toUnit Z ≫ s)).apply_symm_apply _
    change lift (toUnit Y ≫ s) (f ≫ i) ≫ q = f
    have e := congrArg (fun a => f ≫ a) hi
    simpa only [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id] using e
  inv_hom_id := by
    rw [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id]
    exact (D.pointEquiv (toUnit Z ≫ s)).apply_symm_apply _

@[reassoc] lemma comp_sectionIso_hom {W : Over S} (y : W ⟶ Y) :
    y ≫ (D.sectionIso s).hom = lift (toUnit W ≫ s) y ≫ q := by
  change y ≫ lift (toUnit Y ≫ s) (𝟙 Y) ≫ q = _
  rw [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id]

end IsTwist

namespace TwistedTorsor

variable {P : FppfTorsor H} {R : FppfTorsor G} [ModObj H.X R.X]
  (D : TwistedTorsor P R) (s : 𝟙_ (Over S) ⟶ P.X)

/-- Unit comparison for twisting by a torsor with a chosen section. -/
def unitHom : R ⟶ D.Q where
  iso := D.isTwist.sectionIso s
  equivariant g r := by
    rw [IsTwist.comp_sectionIso_hom, IsTwist.comp_sectionIso_hom, D.equivariant]

@[reassoc] lemma comp_unitHom {W : Over S} (r : W ⟶ R.X) :
    r ≫ (D.unitHom s).iso.hom = lift (toUnit W ≫ s) r ≫ D.q :=
  D.isTwist.comp_sectionIso_hom s r

theorem unitHom_descend {V : Over S} [ModObj G.X V] (a : R.EquivariantMap V)
    (hi : ∀ {W : Over S} (h : W ⟶ H.X) (r : W ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom) :
    (D.unitHom s).iso.hom ≫ (D.descend a hi).hom = a.hom := by
  exact (D.lift_descend a hi (toUnit R.X ≫ s) (𝟙 R.X)).trans (Category.id_comp _)

end TwistedTorsor

variable [IsCommMonObj H.X] (R : FppfTorsor H)

/-- Commutativity turns the right action by inversion into another left action. -/
@[instance_reducible]
def inverseAction : ModObj H.X R.X :=
  schemeActionOfPointLaws (H := H) (R.actRight (snd H.X R.X) (fst H.X R.X))
    (by
      intro W r
      rw [actRight_natural, lift_fst, lift_snd, actRight_one])
    (by
      intro W h k r
      simp only [actRight_natural, lift_fst, lift_snd]
      rw [mul_comm h k, actRight_mul])

lemma inverseAction_smul {W : Over S} (h : W ⟶ H.X) (r : W ⟶ R.X) :
    (letI := R.inverseAction; h • r) = h⁻¹ • r := by
  change lift h r ≫ R.actRight (snd H.X R.X) (fst H.X R.X) = R.actRight r h
  rw [actRight_natural, lift_fst, lift_snd]

/-- The balanced product of two left torsors, with its representative map. -/
structure ContractedProduct (P R : FppfTorsor H) where
  Q : FppfTorsor H
  q : P.X ⊗ R.X ⟶ Q.X
  smul_left : ∀ {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X) (r : W ⟶ R.X),
    lift (h • p) r ≫ q = h • (lift p r ≫ q)
  smul_right : ∀ {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X) (r : W ⟶ R.X),
    lift p (h • r) ≫ q = h • (lift p r ≫ q)
  isIso_pair : IsIso (lift (fst P.X R.X) q)

namespace ContractedProduct

variable {P R : FppfTorsor H} (D : ContractedProduct P R)

omit [IsCommMonObj H.X] in
theorem balanced {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X) (r : W ⟶ R.X) :
    lift (h • p) r ≫ D.q = lift p (h • r) ≫ D.q := by
  rw [D.smul_left, D.smul_right]

theorem isTwist : @IsTwist S H P R.X D.Q.X R.inverseAction D.q := by
  refine @IsTwist.mk S H P R.X D.Q.X R.inverseAction D.q ?_ D.isIso_pair
  intro W h p r
  rw [inverseAction_smul, D.balanced, smul_inv_smul]

theorem effectiveEpi : EffectiveEpi D.q.left :=
  @IsTwist.effectiveEpi S H P R.X D.Q.X R.inverseAction D.q D.isTwist

theorem hom_ext {V : Over S} {a b : D.Q.X ⟶ V}
    (h : ∀ {W : Over S} (p : W ⟶ P.X) (r : W ⟶ R.X),
      lift p r ≫ D.q ≫ a = lift p r ≫ D.q ≫ b) : a = b :=
  @IsTwist.hom_ext S H P R.X D.Q.X R.inverseAction D.q D.isTwist V a b h

theorem local_lift_ext {W V : Over S} (z : W ⟶ D.Q.X) {a b : W ⟶ V}
    (h : ∀ {U : Over S} (t : U ⟶ W) (p : U ⟶ P.X) (r : U ⟶ R.X),
      lift p r ≫ D.q = t ≫ z → t ≫ a = t ≫ b) : a = b :=
  @IsTwist.local_lift_ext S H P R.X D.Q.X R.inverseAction D.q D.isTwist W V z a b h

/-- The universal property for balanced maps. -/
theorem existsUnique_desc {V : Over S} (a : P.X ⊗ R.X ⟶ V)
    (ha : ∀ {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X) (r : W ⟶ R.X),
      lift (h • p) r ≫ a = lift p (h • r) ≫ a) :
    ∃! b : D.Q.X ⟶ V, D.q ≫ b = a := by
  apply @IsTwist.existsUnique_desc S H P R.X D.Q.X R.inverseAction D.q D.isTwist V a
  intro W h p r
  rw [inverseAction_smul, ha, smul_inv_smul]

/-- The left unit of the product for a choice of section of its first factor. -/
def unitHom (s : 𝟙_ (Over S) ⟶ P.X) : R ⟶ D.Q where
  iso := @IsTwist.sectionIso S H P R.X D.Q.X R.inverseAction D.q D.isTwist s
  equivariant := by
    intro W h r
    change (h • r) ≫ lift (toUnit R.X ≫ s) (𝟙 _) ≫ D.q =
      h • (r ≫ lift (toUnit R.X ≫ s) (𝟙 _) ≫ D.q)
    simp only [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id, D.smul_right]

@[reassoc] lemma comp_unitHom (s : 𝟙_ (Over S) ⟶ P.X) {W : Over S} (r : W ⟶ R.X) :
    r ≫ (D.unitHom s).iso.hom = lift (toUnit W ≫ s) r ≫ D.q :=
  @IsTwist.comp_sectionIso_hom S H P R.X D.Q.X R.inverseAction D.q D.isTwist s W r

theorem nonempty (twist : TwistedTorsorStatement.{u}) [IsAffineHom H.X.hom]
    (P R : FppfTorsor H) : Nonempty (ContractedProduct P R) := by
  obtain ⟨⟨Q, q, hi, hpair, he⟩⟩ := @twist S H H _ _ P R R.inverseAction (by
    intro W h g r
    rw [inverseAction_smul, inverseAction_smul, ← mul_smul, ← mul_smul, mul_comm])
  refine ⟨Q, q, ?_, he, hpair⟩
  intro W h p r
  have e := hi h p (h • r)
  rw [inverseAction_smul, inv_smul_smul, he] at e
  exact e

end ContractedProduct
end Langlands.GroupScheme.FppfTorsor
