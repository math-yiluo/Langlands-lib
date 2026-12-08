import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.GroupScheme.PointwiseSchemeAction
import Langlands.GroupScheme.Products
import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.Shimura.Unitary.ExchangeInvolution

/-! # The Gram action and its similitude stabilizer -/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.AlgebraInvolution

/-- Change a Gram unit by an invertible algebra element and a scalar multiplier. -/
def gramTransform {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ : AlgebraInvolution R A) (p : Aˣ × Rˣ) (m : Aˣ) : Aˣ :=
  p.1 * m * (σ.similitudeCompanion p)⁻¹

section

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (σ : AlgebraInvolution R A)

theorem gramTransform_eq (p : Aˣ × Rˣ) (m : Aˣ) :
    σ.gramTransform p m = p.1 * m * σ.units p.1 * (scalarUnits p.2)⁻¹ := by
  change p.1 * m * (scalarUnits p.2 * (σ.units p.1)⁻¹)⁻¹ = _
  rw [mul_inv_rev, inv_inv, mul_assoc (p.1 * m)]

@[simp] theorem one_gramTransform (m : Aˣ) : σ.gramTransform 1 m = m := by
  simp [gramTransform]

theorem mul_gramTransform (p q : Aˣ × Rˣ) (m : Aˣ) :
    σ.gramTransform (p * q) m = σ.gramTransform p (σ.gramTransform q m) := by
  simp only [gramTransform, Prod.fst_mul, _root_.map_mul, mul_inv_rev]
  group

theorem gramTransform_one_eq_one_iff (p : Aˣ × Rˣ) :
    σ.gramTransform p 1 = 1 ↔ p ∈ σ.similitudes := by
  change p.1 * 1 * (σ.similitudeCompanion p)⁻¹ = 1 ↔ p.1 = σ.similitudeCompanion p
  rw [mul_one, mul_inv_eq_one]

end

namespace SchemeModel

variable {k A : Type} [Field k] [Ring A] [Algebra k A] {d : ℕ}
  (b : Module.Basis (Fin d) k A) (σ : AlgebraInvolution k A)

local notation "S" => Spec (CommRingCat.of k)
local notation "V" => FiniteAlgebraUnits.groupScheme b
local notation "G" => groupScheme b σ
local notation "Test(" C ")" => (algSpec (CommRingCat.of k)).obj (op C)

/-- The product of the algebra-unit group with the scalar multiplicative group. -/
abbrev gramActingGroup : GroupScheme S := V ⊗ (Gm S).toGrp

local notation "H" => gramActingGroup b
private abbrev sections (T : Over S) := ((algΓ (CommRingCat.of k)).obj T).unop

/-- At any test scheme the acting group consists of an algebra unit and a scalar unit. -/
def gramActingPoints (T : Over S) :
    (T ⟶ (H).X) ≃* ((sections T) ⊗[k] A)ˣ × (sections T)ˣ :=
  (productPointsEquiv V (Gm S).toGrp T).trans
    ((FiniteAlgebraUnits.pointsEquiv b T).prodCongr (Gm.pointsEquiv S T))

/-- The acting-group coordinates on an affine test algebra. -/
def gramActingAffinePoints (C : CommAlgCat k) :
    (Test(C) ⟶ (H).X) ≃* (C ⊗[k] A)ˣ × Cˣ :=
  (productPointsEquiv V (Gm S).toGrp (Test(C))).trans
    ((FiniteAlgebraUnits.affinePointsEquiv b C).prodCongr (Gm.affinePointsEquiv (Test(C)).hom))

private def unitMap {C D : CommAlgCat k} (f : C ⟶ D) : (C ⊗[k] A)ˣ →* (D ⊗[k] A)ˣ :=
  Units.map (changeCoefficients f.hom).toMonoidHom

private def pairMap {C D : CommAlgCat k} (f : C ⟶ D) :
    ((C ⊗[k] A)ˣ × Cˣ) →* ((D ⊗[k] A)ˣ × Dˣ) :=
  (unitMap f).prodMap (Units.map f.hom.toMonoidHom)

theorem gramActingPoints_naturality {T T' : Over S} (f : T' ⟶ T) (p : T ⟶ (H).X) :
    gramActingPoints b T' (f ≫ p) =
      pairMap ((algΓ (CommRingCat.of k)).map f).unop (gramActingPoints b T p) := by
  apply Prod.ext
  · exact FiniteAlgebraUnits.pointsEquiv_naturality b f (p ≫ fst (V).X (Gm S).X)
  · exact Gm.pointsEquiv_naturality S f (p ≫ snd (V).X (Gm S).X)

theorem gramActingAffinePoints_naturality {C D : CommAlgCat k} (f : C ⟶ D)
    (p : Test(C) ⟶ (H).X) :
    gramActingAffinePoints b D ((algSpec (CommRingCat.of k)).map f.op ≫ p) =
      pairMap f (gramActingAffinePoints b C p) := by
  apply Prod.ext
  · change FiniteAlgebraUnits.affinePointsEquiv b D
      (((algSpec (CommRingCat.of k)).map f.op ≫ p) ≫ fst (V).X (Gm S).X) = _
    rw [Category.assoc]
    exact FiniteAlgebraUnits.affinePointsEquiv_naturality b f (p ≫ fst (V).X (Gm S).X)
  · change Gm.affinePointsEquiv (Test(D)).hom
      (((algSpec (CommRingCat.of k)).map f.op ≫ p) ≫ snd (V).X (Gm S).X) = _
    rw [Category.assoc]
    exact Gm.affinePointsEquiv_naturality (CommRingCat.ofHom f.hom.toRingHom)
      (Test(C)).hom (p ≫ snd (V).X (Gm S).X)

private abbrev affineSectionMap (C : CommAlgCat k) : sections (Test(C)) ⟶ C :=
  (Corepresented.affineSectionsIso (R := CommRingCat.of k) C).hom

private theorem unitPoints_affine (C : CommAlgCat k) (m : Test(C) ⟶ (V).X) :
    unitMap (A := A) (C := sections (Test(C))) (D := C) (affineSectionMap C)
        (FiniteAlgebraUnits.pointsEquiv b (Test(C)) m) =
      FiniteAlgebraUnits.affinePointsEquiv b C m :=
  Corepresented.map_affineSectionsIso_pointsEquiv (FiniteAlgebraUnits.functor k A)
    (FiniteAlgebraUnits.corepresentableBy b) C m

private theorem gramActingPoints_affine (C : CommAlgCat k) (p : Test(C) ⟶ (H).X) :
    pairMap (A := A) (C := sections (Test(C))) (D := C)
      (affineSectionMap C) (gramActingPoints b (Test(C)) p) =
      gramActingAffinePoints b C p := by
  apply Prod.ext
  · exact unitPoints_affine b C _
  · apply Units.ext
    change (affineSectionMap C).hom
      (Gm.pointsEquiv S (Test(C)) (p ≫ snd (V).X (Gm S).X)).val =
        (Gm.affinePointsEquiv (Test(C)).hom (p ≫ snd (V).X (Gm S).X)).val
    rw [Gm.affinePointsEquiv_val]
    have h := Corepresented.affineSectionsIso_hom_ringHom (R := CommRingCat.of k) C
    change (affineSectionMap C).hom.toRingHom _ = (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom _
    rw [show (affineSectionMap C).hom.toRingHom = _ from h]
    rfl

private theorem unitMap_transform {C D : CommAlgCat k} (f : C ⟶ D)
    (p : (C ⊗[k] A)ˣ × Cˣ) (m : (C ⊗[k] A)ˣ) :
    unitMap f ((σ.baseChange C).gramTransform p m) =
      (σ.baseChange D).gramTransform (pairMap f p) (unitMap f m) := by
  have hi : unitMap f ((σ.baseChange C).units p.1) =
      (σ.baseChange D).units (unitMap f p.1) :=
    Units.ext (σ.changeCoefficients_involution f.hom p.1.val)
  have hc : unitMap f (scalarUnits (A := C ⊗[k] A) p.2) =
      scalarUnits (Units.map f.hom.toMonoidHom p.2) :=
    Units.ext (changeCoefficients_scalar f.hom p.2.val)
  simp only [gramTransform_eq, _root_.map_mul, map_inv, hi, hc]
  rfl

private def transform {T : Over S} (p : T ⟶ (H).X) (m : T ⟶ (V).X) : T ⟶ (V).X :=
  (FiniteAlgebraUnits.pointsEquiv b T).symm
    ((σ.baseChange (sections T)).gramTransform
      (gramActingPoints b T p) (FiniteAlgebraUnits.pointsEquiv b T m))

private theorem transform_naturality {T T' : Over S} (f : T' ⟶ T)
    (p : T ⟶ (H).X) (m : T ⟶ (V).X) :
    f ≫ transform b σ p m = transform b σ (f ≫ p) (f ≫ m) := by
  apply (FiniteAlgebraUnits.pointsEquiv b T').injective
  rw [FiniteAlgebraUnits.pointsEquiv_naturality, transform, MulEquiv.apply_symm_apply,
    transform, MulEquiv.apply_symm_apply, gramActingPoints_naturality,
    FiniteAlgebraUnits.pointsEquiv_naturality]
  exact unitMap_transform σ _ _ _

/-- The natural Gram action of algebra units and scalar units on the algebra-unit scheme. -/
def gramAction : PointwiseSchemeAction (H) (V).X where
  hom := transform b σ (fst (H).X (V).X) (snd (H).X (V).X)
  one_left x := by
    rw [transform_naturality, lift_fst, lift_snd]
    simp only [transform, _root_.map_one, one_gramTransform, MulEquiv.symm_apply_apply]
  mul_left p q m := by
    simp only [transform_naturality, lift_fst, lift_snd]
    simp only [transform,
      MulEquiv.apply_symm_apply, _root_.map_mul, mul_gramTransform]

theorem gramAction_apply {T : Over S} (p : T ⟶ (H).X) (m : T ⟶ (V).X) :
    (gramAction b σ).act p m = transform b σ p m := by
  rw [PointwiseSchemeAction.act, gramAction, transform_naturality, lift_fst, lift_snd]

set_option maxHeartbeats 1500000 in
/-- On affine tests the scheme action is the algebraic Gram transformation. -/
theorem gramAction_affine (C : CommAlgCat k) (p : Test(C) ⟶ (H).X) (m : Test(C) ⟶ (V).X) :
    FiniteAlgebraUnits.affinePointsEquiv b C ((gramAction b σ).act p m) =
      (σ.baseChange C).gramTransform (gramActingAffinePoints b C p)
        (FiniteAlgebraUnits.affinePointsEquiv b C m) := by
  rw [← unitPoints_affine b C ((gramAction b σ).act p m), gramAction_apply,
    transform, MulEquiv.apply_symm_apply, unitMap_transform, gramActingPoints_affine,
    unitPoints_affine]

private def similitudePointsInActingGroup (T : Over S) :
    (T ⟶ (G).X) →* (T ⟶ (H).X) :=
  (gramActingPoints b T).symm.toMonoidHom.comp
    ((σ.baseChange (sections T)).similitudes.subtype.comp (pointsEquiv b σ T).toMonoidHom)

private theorem similitudePointsInActingGroup_naturality {T T' : Over S} (f : T' ⟶ T)
    (x : T ⟶ (G).X) :
    similitudePointsInActingGroup b σ T' (f ≫ x) =
      f ≫ similitudePointsInActingGroup b σ T x := by
  apply (gramActingPoints b T').injective
  rw [gramActingPoints_naturality]
  simp only [similitudePointsInActingGroup, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, pointsEquiv_naturality]
  rfl

/-- The inclusion of the similitude group into the acting group. -/
def gramStabilizer : G ⟶ H :=
  homOfPoints (similitudePointsInActingGroup b σ)
    (similitudePointsInActingGroup_naturality b σ)

theorem gramStabilizer_points {T : Over S} (x : T ⟶ (G).X) :
    gramActingPoints b T (x ≫ (gramStabilizer b σ).hom.hom) = (pointsEquiv b σ T x).val := by
  simp [gramStabilizer, similitudePointsInActingGroup]

set_option maxHeartbeats 1500000 in
theorem gramStabilizer_affinePoints (C : CommAlgCat k) (x : Test(C) ⟶ (G).X) :
    gramActingAffinePoints b C (x ≫ (gramStabilizer b σ).hom.hom) =
      (affinePointsEquiv b σ C x).val := by
  rw [← gramActingPoints_affine, gramStabilizer_points]
  have h := Corepresented.map_affineSectionsIso_pointsEquiv (R := CommRingCat.of k)
    σ.similitudeFunctor.{0, 0, 0} (σ.similitudeCorepresentableBy b) C x
  have h' := congrArg (fun y : (σ.baseChange C).similitudes => y.val) h
  exact h'

instance : Mono (gramStabilizer b σ).hom.hom := by
  constructor
  intro T x y h
  apply (pointsEquiv b σ T).injective
  exact Subtype.val_injective <| by
    simpa only [gramStabilizer_points] using congrArg (gramActingPoints b T) h

theorem gramStabilizer_exists_iff {T : Over S} (p : T ⟶ (H).X) :
    (∃ x : T ⟶ (G).X, x ≫ (gramStabilizer b σ).hom.hom = p) ↔
      (gramAction b σ).act p 1 = 1 := by
  rw [gramAction_apply]
  have h : transform b σ p 1 = 1 ↔
      gramActingPoints b T p ∈ (σ.baseChange (sections T)).similitudes := by
    rw [← (FiniteAlgebraUnits.pointsEquiv b T).injective.eq_iff]
    simpa only [transform, MulEquiv.apply_symm_apply, _root_.map_one] using
      (σ.baseChange (sections T)).gramTransform_one_eq_one_iff (gramActingPoints b T p)
  rw [h]
  constructor
  · rintro ⟨x, rfl⟩
    rw [gramStabilizer_points]
    exact (pointsEquiv b σ T x).property
  · intro hp
    refine ⟨(pointsEquiv b σ T).symm ⟨gramActingPoints b T p, hp⟩, ?_⟩
    apply (gramActingPoints b T).injective
    rw [gramStabilizer_points, MulEquiv.apply_symm_apply]

end SchemeModel

end Langlands.Shimura.AlgebraInvolution
