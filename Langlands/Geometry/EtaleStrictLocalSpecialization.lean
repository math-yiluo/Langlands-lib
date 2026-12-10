import Langlands.Geometry.EtaleStrictLocalSections
import Langlands.Geometry.EtaleFrobeniusFieldAction

/-! # Equivariant specialization of locally constant section diagrams -/

noncomputable section

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open _root_.AlgebraicGeometry CategoryTheory Opposite
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Cohomology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
variable (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
variable (hS : ∀ m, IsFiniteLocallyConstantEtaleSheaf (S.obj m))

local notation "I[" f "]" => inverseImage f R
local notation "Spec[" T "]" => Spec (CommRingCat.of T)

/-- Identify section diagrams at two points by restricting from a common
strictly henselian local lift. -/
def strictLocalSpecializationIso {B C : Type u} [CommRing B] [CommRing C]
    [IsStrictlyHenselianLocalRing B] [IsStrictlyHenselianLocalRing C]
    {p : Spec[A] ⟶ X} {q : Spec[B] ⟶ X} {r : Spec[C] ⟶ X}
    {f : Spec[B] ⟶ Spec[A]} {g : Spec[C] ⟶ Spec[A]} (hf : f ≫ p = q) (hg : g ≫ p = r) :
    (S ⋙ I[q]) ⋙ sections Spec[B] R ≅ (S ⋙ I[r]) ⋙ sections Spec[C] R :=
  (modelSectionsStrictLocalIso S hS f hf).symm ≪≫ modelSectionsStrictLocalIso S hS g hg

set_option maxHeartbeats 1500000 in
private theorem restrict_pointSectionsPullback {D : Type u} [CommRing D]
    [IsStrictlyHenselianLocalRing D] {p : Spec[A] ⟶ X} {x : Spec[D] ⟶ X}
    {i : Spec[D] ⟶ Spec[A]} (hi : i ≫ p = x)
    {a : Spec[A] ⟶ Spec[A]} {b : Spec[D] ⟶ Spec[D]}
    (ha : a ≫ p = p) (hb : b ≫ x = x) (h : i ≫ a = b ≫ i) :
    pointSectionsPullback S p a ha ≫ (modelSectionsStrictLocalIso S hS i hi).hom =
      (modelSectionsStrictLocalIso S hS i hi).hom ≫ pointSectionsPullback S x b hb := by
  have hc : (b ≫ i) ≫ p = x := by rw [Category.assoc, hi, hb]
  change modelSectionsPullback S a ha ≫ modelSectionsPullback S i hi =
    modelSectionsPullback S i hi ≫ modelSectionsPullback S b hb
  rw [modelSectionsPullback_comp S ha hi hc h, modelSectionsPullback_comp S hi hb hc rfl]

set_option maxHeartbeats 1500000 in
/-- Restriction from a common lift intertwines point actions when the maps on
the lift and the two points commute with both restrictions. -/
theorem strictLocalSpecializationIso_equivariant
    {B C : Type u} [CommRing B] [CommRing C]
    [IsStrictlyHenselianLocalRing B] [IsStrictlyHenselianLocalRing C]
    {p : Spec[A] ⟶ X} {q : Spec[B] ⟶ X} {r : Spec[C] ⟶ X}
    {f : Spec[B] ⟶ Spec[A]} {g : Spec[C] ⟶ Spec[A]} (hf : f ≫ p = q) (hg : g ≫ p = r)
    {a : Spec[A] ⟶ Spec[A]} {b : Spec[B] ⟶ Spec[B]} {c : Spec[C] ⟶ Spec[C]}
    (ha : a ≫ p = p) (hb : b ≫ q = q) (hc : c ≫ r = r)
    (hfb : f ≫ a = b ≫ f) (hgc : g ≫ a = c ≫ g) :
    pointSectionsPullback S q b hb ≫ (strictLocalSpecializationIso S hS hf hg).hom =
      (strictLocalSpecializationIso S hS hf hg).hom ≫ pointSectionsPullback S r c hc := by
  let e := modelSectionsStrictLocalIso S hS f hf
  let d := modelSectionsStrictLocalIso S hS g hg
  change pointSectionsPullback S q b hb ≫ e.inv ≫ d.hom =
    (e.inv ≫ d.hom) ≫ pointSectionsPullback S r c hc
  have h₁ : pointSectionsPullback S p a ha ≫ e.hom = e.hom ≫ pointSectionsPullback S q b hb :=
    restrict_pointSectionsPullback S hS hf ha hb hfb
  have h₂ : pointSectionsPullback S p a ha ≫ d.hom = d.hom ≫ pointSectionsPullback S r c hc :=
    restrict_pointSectionsPullback S hS hg ha hc hgc
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc e.hom, ← h₁, Category.assoc, e.hom_inv_id_assoc, h₂]
  simp

end Langlands.Geometry.EtaleDerivedGlobalPullback
