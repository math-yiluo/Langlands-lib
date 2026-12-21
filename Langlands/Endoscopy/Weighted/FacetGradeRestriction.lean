import Langlands.Endoscopy.Weighted.FacetNormalization

/-! # Finite grade maps for a subsystem and pullback of its tests -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S W : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {s : Transport S k} {h : S ⊆ R}

@[simp] theorem insertRoots_inclusion {L : Type*} [Zero L] (h : S ⊆ R) (z : S → L) (a : S) :
    insertRoots h z (Set.inclusion h a) = z a := by
  simp [insertRoots, a.property]

namespace Transport.Restricts

variable (hs : t.Restricts s h) (v : ToralPoint D ℚ) (d : ℚ)

include hs in
theorem index_outside (τ : TameOperator k) {a : R} (ha : a.val ∉ S) : (t.index τ a).val ∉ S := by
  intro hmem
  let b : S := ⟨(t.index τ a).val, hmem⟩
  have he : t.index τ (Set.inclusion h ((s.index τ).symm b)) = t.index τ a := by
    rw [← hs.index, Equiv.apply_symm_apply]
  rw [← (t.index τ).injective he] at ha
  exact ha ((s.index τ).symm b).property

include hs in
theorem insert_mem (z : s.grade v d) :
    (z.val.1, insertRoots h z.val.2) ∈ t.grade v d := by
  obtain ⟨ht, hr, et, er⟩ := z.property
  refine ⟨ht, ?_, fun τ χ => by rw [← hs.weight]; exact et τ χ, ?_⟩
  · intro a hden
    by_cases ha : a.val ∈ S
    · exact (insertRoots_inclusion h z.val.2 ⟨a.val, ha⟩).trans (hr ⟨a.val, ha⟩ hden)
    · simp [insertRoots, ha]
  · intro τ a
    by_cases ha : a.val ∈ S
    · let b : S := ⟨a.val, ha⟩
      change insertRoots h z.val.2 (t.index τ (Set.inclusion h b)) =
        (t.residue τ (Set.inclusion h b) : AlgebraicClosure k) *
          τ.onGrade (rootDepth v d b) (insertRoots h z.val.2 (Set.inclusion h b))
      rw [← hs.index, ← hs.residue, insertRoots_inclusion, insertRoots_inclusion, er]
    · simp [insertRoots, ha, hs.index_outside τ ha]

/-- Preserve the toral part and extend the root entries by zero. -/
def includeGrade (hs : t.Restricts s h) : s.grade v d →+ t.grade v d where
  toFun z := ⟨_, hs.insert_mem v d z⟩
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext a
    simp [insertRoots]
  map_add' z z' := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext a
    by_cases ha : a.val ∈ S <;> simp [insertRoots, ha]

/-- Forget exactly the omitted root coordinates. -/
def projectGrade (hs : t.Restricts s h) : t.grade v d →+ s.grade v d where
  toFun z := ⟨(z.val.1, fun a => z.val.2 (Set.inclusion h a)), by
    obtain ⟨ht, hr, et, er⟩ := z.property
    refine ⟨ht, fun a => hr (Set.inclusion h a), fun τ χ => by rw [hs.weight]; exact et τ χ, ?_⟩
    intro τ a
    change z.val.2 (Set.inclusion h (s.index τ a)) = _
    rw [hs.index, hs.residue]
    exact er τ (Set.inclusion h a)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem project_include (z : s.grade v d) :
    hs.projectGrade v d (hs.includeGrade v d z) = z := by
  apply Subtype.ext
  exact Prod.ext rfl (funext (insertRoots_inclusion h z.val.2))

theorem include_injective : Function.Injective (hs.includeGrade v d) :=
  Function.LeftInverse.injective (hs.project_include v d)

theorem mem_range_iff (z : t.grade v d) :
    z ∈ (hs.includeGrade v d).range ↔ ∀ a : R, a.val ∉ S → z.val.2 a = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ a ha
    change insertRoots h y.val.2 a = 0
    simp [insertRoots, ha]
  · intro hz
    refine ⟨hs.projectGrade v d z, Subtype.ext (Prod.ext rfl ?_)⟩
    funext a
    change insertRoots h (fun b => z.val.2 (Set.inclusion h b)) a = z.val.2 a
    by_cases ha : a.val ∈ S
    · simp [insertRoots, ha]
    · simp [insertRoots, ha, hz a ha]

variable {q : Transport W k} {l : W ⊆ S}

include hs in
theorem trans (hq : s.Restricts q l) : t.Restricts q (l.trans h) where
  weight τ := (hq.weight τ).trans (hs.weight τ)
  index τ a := (congrArg (Set.inclusion h) (hq.index τ a)).trans
    (hs.index τ (Set.inclusion l a))
  shift τ a := (hq.shift τ a).trans (hs.shift τ (Set.inclusion l a))
  residue τ a := (hq.residue τ a).trans (hs.residue τ (Set.inclusion l a))

theorem include_trans (hq : s.Restricts q l) (z : q.grade v d) :
    hs.includeGrade v d (hq.includeGrade v d z) = (hs.trans hq).includeGrade v d z :=
  Subtype.ext (Prod.ext rfl (insertRoots_trans h l z.val.2))

end Transport.Restricts

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {E : Chart S P} {j : E.G ⟶ C.G}
  {f : C.Coordinates} {b : E.Coordinates}

namespace Chart.Coordinates.Restricts

variable (hf : f.Restricts b h j) (hs : t.Restricts s h) (v : ToralPoint D ℚ) (d : ℚ)
    (hd : (f.leading v d).range ≤ t.grade v d) (hd' : (b.leading v d).range ≤ s.grade v d)

theorem reduce_map (X : b.lattice v d) :
    f.reduce v d t hd ⟨Lie.targetMapLinear j F X.val, (hf.lattice v d _).mpr X.property⟩ =
      hs.includeGrade v d (b.reduce v d s hd' X) :=
  Subtype.ext (hf.leading v d X)

open scoped Classical in
include hf in
/-- Pullback along the Lie inclusion commutes with inflation by zero. -/
theorem pullback_test (φ : t.grade v d → ℂ) (X : RationalLie.Space E.G) :
    (if hx : Lie.targetMapLinear j F X ∈ f.lattice v d then
      φ (f.reduce v d t hd ⟨_, hx⟩) else 0) =
    (if hx : X ∈ b.lattice v d then
      (φ ∘ hs.includeGrade v d) (b.reduce v d s hd' ⟨X, hx⟩) else 0) := by
  by_cases hx : X ∈ b.lattice v d
  · rw [dite_eq_left hx, dite_eq_left ((hf.lattice v d _).mpr hx)]
    exact congrArg φ (hf.reduce_map hs v d hd hd' ⟨X, hx⟩)
  · rw [dite_eq_right hx, dite_eq_right (mt (hf.lattice v d _).mp hx)]

end Chart.Coordinates.Restricts
end Langlands.Endoscopy.Weighted.Facet
