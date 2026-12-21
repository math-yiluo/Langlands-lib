import Langlands.Endoscopy.GenericIntertwining.ComponentModel

/-! # Extension by zero from a parabolic inside an open subgroup

When the parabolic subgroup `D.P` of `G` lies in an open subgroup `H`, normalized
induction from the restricted parabolic `part` on `H` embeds into the restriction to `H`
of normalized induction on `G`: a section on `H` is extended by zero off `H`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open Induction

universe g v

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G} {D : Parabolic G}
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The unipotent radical lies in every subgroup containing the parabolic. -/
theorem radical_le (hP : D.P ≤ H) : D.N ≤ H :=
  D.split.unipotent_le.trans hP

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]

/-- The identity of the carrier, from the normalized coefficients of the restricted
parabolic to the ambient normalized coefficients. -/
def zeroCoefficient (ho : IsOpen (H : Set G)) (hP : D.P ≤ H) (π : Representation ℂ D.M V) :
    Representation.IntertwiningMap
      (Reflection.fullCoefficient (part (radical_le hP)) (leviPart (radical_le hP) π))
      ((Reflection.fullCoefficient D π).comp (Subgroup.subgroupOfEquivOfLe hP).toMonoidHom) where
  toLinearMap := LinearMap.id
  isIntertwining' p := by
    ext x
    change ((part (radical_le hP)).half.toMonoidHom p : ℂ) •
        π (H.subtype.subgroupComap D.M ((part (radical_le hP)).split.projection p)) x =
      (D.half.toMonoidHom (H.subtype.subgroupComap D.P p) : ℂ) •
        π (D.split.projection (H.subtype.subgroupComap D.P p)) x
    rw [part_half (radical_le hP) ho p, part_projection (radical_le hP) p]

/-- Extension by zero: a section for the restricted parabolic on `H` becomes the section on
`G` with the same values on `H` and zero elsewhere. -/
def zeroExtension (ho : IsOpen (H : Set G)) (hP : D.P ≤ H) (π : Representation ℂ D.M V) :
    ((part (radical_le hP)).ind (leviPart (radical_le hP) π)).IntertwiningMap
      ((D.ind π).comp H.subtype) :=
  (Reflection.stageInclusion ho hP (Reflection.fullCoefficient D π)).comp
    (smoothInducedMap _ (zeroCoefficient ho hP π))

open Classical in
theorem zeroExtension_eval (ho : IsOpen (H : Set G)) (hP : D.P ≤ H)
    (π : Representation ℂ D.M V) (f : (part (radical_le hP)).sections (leviPart (radical_le hP) π))
    (x : G) :
    D.eval π (zeroExtension ho hP π f) x =
      if h : x ∈ H then (part (radical_le hP)).eval (leviPart (radical_le hP) π) f ⟨x, h⟩
      else 0 :=
  Reflection.stageInclusion_eval ho hP (Reflection.fullCoefficient D π) _ x

/-- On `H` the extension has the original values. -/
theorem zeroExtension_eval_mem (ho : IsOpen (H : Set G)) (hP : D.P ≤ H)
    (π : Representation ℂ D.M V) (f : (part (radical_le hP)).sections (leviPart (radical_le hP) π))
    (h : H) :
    D.eval π (zeroExtension ho hP π f) h =
      (part (radical_le hP)).eval (leviPart (radical_le hP) π) f h := by
  classical
  rw [zeroExtension_eval, dite_eq_left h.property]

/-- Off `H` the extension vanishes. -/
theorem zeroExtension_eval_not_mem (ho : IsOpen (H : Set G)) (hP : D.P ≤ H)
    (π : Representation ℂ D.M V) (f : (part (radical_le hP)).sections (leviPart (radical_le hP) π))
    {x : G} (hx : x ∉ H) :
    D.eval π (zeroExtension ho hP π f) x = 0 := by
  classical
  rw [zeroExtension_eval, dite_eq_right hx]

end Langlands.Endoscopy.GenericIntertwining.Component
