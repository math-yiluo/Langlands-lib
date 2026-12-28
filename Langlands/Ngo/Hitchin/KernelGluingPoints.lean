import Langlands.Ngo.Hitchin.CameralPicardDefect
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Points of the geometric curve off the open where `j` is an isomorphism -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Ngo.Hitchin.KernelGluing

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k)))
  (t : Spec (.of Ω) ⟶ Spec (.of k))

/-- A section of the geometric curve over `Spec Ω` as an `Ω`-point of `X` over `k`. -/
def toPoint (p : Spec (.of Ω) ⟶ (family X (Over.mk t)).left)
    (hp : p ≫ projection X (Over.mk t) = 𝟙 _) : Over.mk t ⟶ X :=
  Over.homMk (p ≫ (family X (Over.mk t)).hom) (by
    change (p ≫ pullback.snd t X.hom) ≫ X.hom = t
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    change (p ≫ projection X (Over.mk t)) ≫ t = t
    rw [hp, Category.id_comp])

theorem mark_toPoint (p : Spec (.of Ω) ⟶ (family X (Over.mk t)).left)
    (hp : p ≫ projection X (Over.mk t) = 𝟙 _) : mark X (toPoint X t p hp) = p := by
  apply pullback.hom_ext
  · change mark X (toPoint X t p hp) ≫ projection X (Over.mk t) = p ≫ projection X (Over.mk t)
    rw [mark_projection, hp]
    rfl
  · exact pullback.lift_snd _ _ _

variable [IsAlgClosed Ω] [LocallyOfFiniteType X.hom]

instance : LocallyOfFiniteType (projection X (Over.mk t)) := by
  unfold projection
  infer_instance

theorem isClosed_mark (x : Over.mk t ⟶ X) :
    IsClosed ({mark X x (IsLocalRing.closedPoint Ω)} : Set (family X (Over.mk t)).left) :=
  ((pointEquivClosedPoint (projection X (Over.mk t))) ⟨mark X x, mark_projection X x⟩).2

theorem mark_injective : Function.Injective
    (fun x : Over.mk t ⟶ X => mark X x (IsLocalRing.closedPoint Ω)) := by
  intro x y h
  have e : mark X x = mark X y :=
    ext_of_apply_closedPoint_eq (projection X (Over.mk t)) (mark_projection X x)
      (mark_projection X y) h
  ext1
  have ex : mark X x ≫ (family X (Over.mk t)).hom = x.left := pullback.lift_snd _ _ _
  have ey : mark X y ≫ (family X (Over.mk t)).hom = y.left := pullback.lift_snd _ _ _
  rw [← ex, ← ey, e]

/-- Every point of the geometric curve outside `V` is the mark of a point of `S`. -/
theorem exists_mark_of_not_mem (V : (family X (Over.mk t)).left.Opens)
    (S : Finset (Over.mk t ⟶ X))
    (hS : ∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V)
    (q : (family X (Over.mk t)).left) (hq : q ∉ V) :
    ∃ x ∈ S, mark X x (IsLocalRing.closedPoint Ω) = q := by
  classical
  have : JacobsonSpace (Over.mk t).left := inferInstanceAs (JacobsonSpace (Spec (.of Ω)))
  have : JacobsonSpace (family X (Over.mk t)).left :=
    LocallyOfFiniteType.jacobsonSpace (projection X (Over.mk t))
  set M : Set (family X (Over.mk t)).left :=
    ⋃ x ∈ S, {mark X x (IsLocalRing.closedPoint Ω)} with hM
  have hMc : IsClosed M := isClosed_biUnion_finset (fun x _ => isClosed_mark X t x)
  have hZ : IsClosed ((V : Set (family X (Over.mk t)).left)ᶜ) := V.isOpen.isClosed_compl
  have hsub : (V : Set (family X (Over.mk t)).left)ᶜ ∩ closedPoints _ ⊆ M := by
    rintro r ⟨hr, hrc⟩
    let p := pointOfClosedPoint (projection X (Over.mk t)) r hrc
    have hp : p ≫ projection X (Over.mk t) = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    have hm : mark X (toPoint X t p hp) (IsLocalRing.closedPoint Ω) = r := by
      rw [mark_toPoint]
      exact pointOfClosedPoint_apply _ _ _ _
    refine Set.mem_biUnion ((hS _).2 ?_) (Set.mem_singleton_iff.2 hm.symm)
    rw [hm]
    exact hr
  have hcl := JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed
  rw [hZ.closure_eq] at hcl
  have : q ∈ M := by
    have hq' : q ∈ closure ((V : Set (family X (Over.mk t)).left)ᶜ ∩ closedPoints _) := by
      rw [hcl]; exact hq
    exact (closure_minimal hsub hMc) hq'
  obtain ⟨x, hx, hxq⟩ := Set.mem_iUnion₂.1 this
  exact ⟨x, hx, (Set.mem_singleton_iff.1 hxq).symm⟩

end Langlands.Ngo.Hitchin.KernelGluing
