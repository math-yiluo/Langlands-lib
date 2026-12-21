import Langlands.Endoscopy.MW.KSpace

/-! # Choosing the real components of a twisted K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

/-- The ordinary family and a twisted space on a distinguished component. -/
structure PointedFamily where
  group : LocalKGroup ℝ
  f : Frame group.component
  member : f ∈ group.frames
  base : group.Index
  twist : (group.component base).G ≅ (group.component base).G

namespace PointedFamily
variable (D : PointedFamily)

/-- Select precisely the indices satisfying the fixed-image test at the base. -/
abbrev Selected := {i : D.group.Index //
  FixedImage (D.group.component D.base) D.twist (D.f.u D.base i)}

abbrev component (i : D.Selected) := D.group.component i.val

def frame : Frame D.component := D.f.restrict (Function.Embedding.subtype _)

/-- A realization on this particular subfamily, with the given twist at the base. -/
structure Restriction where
  selected : FixedImage (D.group.component D.base) D.twist (D.f.u D.base D.base)
  θ : ∀ i : D.Selected, (D.component i).G ≅ (D.component i).G
  origin : θ ⟨D.base, selected⟩ = D.twist
  maps : SpaceMaps D.frame θ
  enumerate : ∀ i c, Frame.IsCocycle (D.component i) c → FixedImage (D.component i) (θ i) c →
    ∃! j, Frame.SameImage (D.component i) c (D.frame.u i j)

variable {D}

private theorem frame_refl (D : PointedFamily) : D.frame.Equivalent D.frame := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro i j T a x
    rw [MonObj.comp_one, Component.project, MonObj.one_comp, MulAut.conj_apply, one_mul,
      inv_one, mul_one]
  · intro i j σ
    rw [MonObj.comp_one, one_mul, inv_one, mul_one]

namespace Restriction
variable (R : D.Restriction)

/-- Distinguished index of the twisted family. -/
def base : D.Selected := ⟨D.base, R.selected⟩

/-- Give the restricted frame its whole inner class. -/
def family : MultipleGroup ℝ where
  Index := D.Selected
  nonempty := ⟨R.base⟩
  finite := by
    let := D.group.finite
    infer_instance
  component := D.component
  frames := {e | D.frame.Equivalent e}
  isClass := by
    refine ⟨D.frame, ?_, fun _ => Iff.rfl⟩
    exact frame_refl D

/-- The twisted space on the selected components. -/
def toKSpace : KSpace where
  family := R.family
  frame := D.frame
  member := frame_refl D
  θ := R.θ
  maps := R.maps
  cocycle i j := (D.group.isK D.f D.member).1 i.val j.val
  enumerate := R.enumerate

end Restriction
end PointedFamily

/-- Restrict Arthur's ordinary family to the fixed-image indices and realize the
specified space with its automorphism unchanged on the distinguished component. -/
def KSpaceRestrictionStatement : Prop := ∀ D : PointedFamily, Nonempty D.Restriction

/-- Existence of an ordinary family containing the prescribed real group. -/
def OrdinaryFamilyExistenceStatement : Prop :=
  ∀ G : GroupScheme (Spec (CommRingCat.of ℝ)), IsConnectedReductive G →
    ∃ (H : LocalKGroup ℝ) (i : H.Index), (H.component i).G = G

/-- The K-space contains the given twisted space, with its rational chart. -/
def KSpaceExistenceStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))), IsConnectedReductive G → ∀ θ : G ≅ G,
    ∃ (K : KSpace) (i : K.family.Index) (h : (K.family.component i).G = G),
      (h ▸ K.θ i : G ≅ G) = θ

/-- Reduction of the twisted problem to ordinary existence. -/
def KSpaceExistenceReductionStatement : Prop :=
  KSpaceRestrictionStatement ∧ (OrdinaryFamilyExistenceStatement → KSpaceExistenceStatement)

end Langlands.Endoscopy.MW
