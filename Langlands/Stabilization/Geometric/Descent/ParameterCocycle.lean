import Langlands.Stabilization.Geometric.Descent.ParameterFibre

/-! # Common torus representatives of the cochain fibre -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.GaloisCohomology Langlands.ProfiniteCohomology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter.WeylData

open Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] {A B T : Rep.{0} ℤ Gal(AlgebraicClosure F/F)}
  [IsSmoothRep B] [IsSmoothRep T] {W : Type} [Group W] [DistribMulAction W T]
  {j : B ⟶ T} (P : WeylData j W)

omit [IsSmoothRep B] [IsSmoothRep T] in
private theorem inv_difference (g : Gal(AlgebraicClosure F/F)) :
    j.hom (Function.invFun j.hom (P.s - T.ρ g P.s)) = P.s - T.ρ g P.s := by
  obtain ⟨b, hb⟩ := P.stable g
  apply Function.invFun_eq
  exact ⟨-b, by rw [map_neg, hb]; abel⟩

/-- The cocycle of the descendant parameter, with sign `s - γ(s)`. -/
def cocycle : cocycles B 1 :=
  toCocycle B (fun g => Function.invFun j.hom (P.s - T.ρ g P.s))
    ((isLocallyConstant_apply T P.s).comp (fun t => Function.invFun j.hom (P.s - t))) (by
      intro g h
      apply P.injective
      rw [P.inv_difference, map_add, Rep.hom_comm_apply, P.inv_difference, P.inv_difference,
        map_mul, Module.End.mul_apply, map_sub]
      abel)

theorem cocycle_apply (g : Gal(AlgebraicClosure F/F)) :
    j.hom (val B P.cocycle g) = P.s - T.ρ g P.s := by
  rw [cocycle, val_toCocycle, P.inv_difference]

theorem cocycle_unique (a : cocycles B 1)
    (h : ∀ g, j.hom (val B a g) = P.s - T.ρ g P.s) : a = P.cocycle := by
  apply Elliptic.KerOneFiniteLevel.cocycles_ext
  exact fun g => P.injective ((h g).trans (P.cocycle_apply g).symm)

theorem translate_cocycle (b : B) (g : Gal(AlgebraicClosure F/F)) :
    j.hom (val B (P.cocycle - boundary B b) g) = P.s + j.hom b - T.ρ g (P.s + j.hom b) := by
  have h : val B (P.cocycle - boundary B b) g = val B P.cocycle g - val B (boundary B b) g := by
    rw [eq_sub_iff_add_eq, ← val_add, sub_add_cancel]
  rw [h, val_boundary, map_sub, P.cocycle_apply, map_sub, Rep.hom_comm_apply, map_add]
  abel

variable [NumberField F] [IsSmoothRep A] (f : A ⟶ B)

/-- The condition on a torus point for the ambient cocycle, before dividing
by the ambient centre. -/
def AmbientCondition (j : B ⟶ T) (t : T) : Prop :=
  ∃ z ∈ localKernel A, ∀ g, t - T.ρ g t = j.hom (f.hom (val A z g))

theorem ambient_iff (b : B) : AmbientCondition f j (P.s + j.hom b) ↔
    quotient f b ∈ lifts f P.cocycle := by
  rw [mem_lifts]
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, ?_⟩
    apply Elliptic.KerOneFiniteLevel.cocycles_ext
    intro g
    apply P.injective
    rw [val_push, P.translate_cocycle, he]
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, fun g => ?_⟩
    rw [← P.translate_cocycle, ← he, val_push]

/-- All common torus points lying over the given descendant parameter and
satisfying the ambient condition. -/
abbrev Points := {t : T // (∃ b, t = P.s + j.hom b) ∧ AmbientCondition f j t}

def coordinate (t : P.Points f) : B := t.property.1.choose

omit [IsSmoothRep B] [IsSmoothRep T] in
theorem coordinate_spec (t : P.Points f) : t.val = P.s + j.hom (P.coordinate f t) :=
  t.property.1.choose_spec

/-- The class of the torus parameter in the Weyl fibre. -/
def classOf (t : P.Points f) : P.Fibre f P.cocycle :=
  ⟨P.project f (quotient f (P.coordinate f t)), quotient f (P.coordinate f t),
    (P.ambient_iff f _).mp (by rw [← P.coordinate_spec]; exact t.property.2), rfl⟩

theorem classOf_surjective : Function.Surjective (P.classOf f) := by
  rintro ⟨_, y, hy, rfl⟩
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (ambient f) y
  let t : P.Points f := ⟨P.s + j.hom b, ⟨b, rfl⟩, (P.ambient_iff f b).mpr hy⟩
  have hb : P.coordinate f t = b := P.injective (add_left_cancel (P.coordinate_spec f t).symm)
  exact ⟨t, Subtype.ext (congrArg (fun u => P.project f (quotient f u)) hb)⟩

/-- Equivalence uses a representative of a fixed Weyl coset and a translation
by an arbitrary point of the ambient centre. -/
theorem classOf_eq (t u : P.Points f) : P.classOf f u = P.classOf f t ↔
    ∃ w ∈ P.rational, ∃ a, w • t.val = u.val + j.hom (f.hom a) := by
  rw [Subtype.ext_iff]
  change P.project f (quotient f (P.coordinate f u)) =
    P.project f (quotient f (P.coordinate f t)) ↔ _
  rw [P.project_eq_iff, ← P.coordinate_spec f u, ← P.coordinate_spec f t]

/-- The image condition of Proposition 3.1(i) for common torus representatives. -/
theorem points_nonempty : Nonempty (P.Points f) ↔
    ∃ x : cohomology A 1, x ∈ shaOne A ∧ coeffMap f 1 x = cohomologyπ B 1 P.cocycle := by
  refine Iff.trans ?_ (nonempty_iff f P.cocycle)
  rw [← P.fibre_nonempty]
  exact ⟨Nonempty.map (P.classOf f), fun ⟨y⟩ =>
    let ⟨t, _⟩ := P.classOf_surjective f y
    ⟨t⟩⟩

theorem cocycle_mem_of_point (t : P.Points f) : P.cocycle ∈ localKernel B := by
  obtain ⟨x, hx, h⟩ := (P.points_nonempty f).mp ⟨t⟩
  change cohomologyπ B 1 P.cocycle ∈ shaOne B
  rw [← h]
  exact map_mem_sha f hx

end Langlands.Stabilization.Geometric.Descent.Parameter.WeylData
