import Langlands.Endoscopy.Weighted.FacetReduction
import Langlands.Endoscopy.Weighted.UnipotentPushforward

/-! # Positive root coordinates of a rational unipotent radical at a facet -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- The part of the grade supported on strictly positive roots of `w`. -/
def Transport.radical (t : Transport R k) (w : D.X →ₗ[ℤ] ℤ) (v : ToralPoint D ℚ) (d : ℚ) :
    AddSubgroup (t.grade v d) where
  carrier := {z | z.val.1 = 0 ∧ ∀ a : R, w (D.datum.root a) ≤ 0 → z.val.2 a = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    exact ⟨show z.val.1 + w.val.1 = 0 by rw [hz, hw, add_zero], fun a ha =>
      show z.val.2 a + w.val.2 a = 0 by rw [hz' a ha, hw' a ha, add_zero]⟩
  neg_mem' := by
    rintro z ⟨hz, hz'⟩
    exact ⟨show -z.val.1 = 0 by rw [hz, neg_zero], fun a ha =>
      show -z.val.2 a = 0 by rw [hz' a ha, neg_zero]⟩

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

/-- On geometric points the rational cocharacter is in the torus of the
chosen apartment and pairs with its characters according to `w`. -/
def Chart.InApartment (C : Chart R P) (ν : (GmF).toGrp ⟶ C.G) (w : D.X →ₗ[ℤ] ℤ) : Prop :=
  ∀ u : Lie.AffinePoints (GmF).toGrp K, ∃ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
    u ≫ ν.hom.hom = C.point h ∧ ∀ χ : D.X,
      Lie.characterValue (C.L.weight χ) h =
        Lie.characterValue (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) (w χ)) u

/-- The actual Lie subspace of the dynamic radical. -/
def Chart.radicalLie (C : Chart R P) (ν : (GmF).toGrp ⟶ C.G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] :
    Submodule F (RationalLie.Space C.G) :=
  LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F)

/-- In apartment coordinates the rational Lie radical is the positive part.
Projection onto this part preserves rationality and reduction on the radical
has image exactly the positive part of the finite grade. -/
def RadicalSupportStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} (f : C.Coordinates)
    (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] (w : D.X →ₗ[ℤ] ℤ),
    C.InApartment ν w →
    (∀ X, X ∈ C.radicalLie ν ↔ (f.coords X).1 = 0 ∧
      ∀ a : R, w (D.datum.root a) ≤ 0 → (f.coords X).2 a = 0) ∧
    (∀ X, ∃ N : C.radicalLie ν, ∀ a : R, 0 < w (D.datum.root a) →
      (f.coords N.val).2 a = (f.coords X).2 a) ∧
    ∀ (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ)
      (h : (f.leading v d).range = t.grade v d),
      f.reduce v d t h.le '' {X : f.lattice v d | X.val ∈ C.radicalLie ν} =
        (t.radical w v d : Set (t.grade v d))

end Langlands.Endoscopy.Weighted.Facet
