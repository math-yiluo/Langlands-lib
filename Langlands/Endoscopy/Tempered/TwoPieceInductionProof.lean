import Langlands.Endoscopy.Tempered.TwoPieceInductionStatement

/-! # Extension and restriction on two cosets -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Induction
open scoped Classical

universe g v

namespace Sections
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : Subgroup G) (H : OpenSubgroup G) {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ P V)

private abbrev Connected :=
  SmoothFunctions (P.comap H.toSubgroup.subtype) (openSubgroupInducingRepresentation P H σ)

private def value (f : Connected P H σ) (x : G) : V :=
  if hx : x ∈ H then eval _ _ f ⟨x,hx⟩ else 0

omit [IsTopologicalGroup G] in
private theorem on_subgroup (f : Connected P H σ) (x : H) :
    value P H σ f x = eval _ _ f x := by
  rw [value, dite_eq_left x.property]
  rfl

omit [IsTopologicalGroup G] in
private theorem off_subgroup (f : Connected P H σ) (x : G) (hx : x ∉ H) :
    value P H σ f x = 0 := by
  rw [value, dite_eq_right hx]

private def extend (hP : P ≤ H.toSubgroup) (f : Connected P H σ) : SmoothFunctions P σ := by
  let K := Classical.choose f.property
  have hK := Classical.choose_spec f.property
  let L : OpenSubgroup G :=
    ⟨K.toSubgroup.map H.toSubgroup.subtype, H.isOpen.isOpenMap_subtype_val _ K.isOpen⟩
  refine smoothFunctionOf P σ (value P H σ f) ?_ L ?_
  · intro p x
    have hp : (p : G) ∈ H := hP p.property
    by_cases hx : x ∈ H
    · let p' : P.comap H.toSubgroup.subtype := ⟨⟨p,hp⟩,p.property⟩
      rw [value, dite_eq_left (show (p : G) * x ∈ H from H.mul_mem hp hx), value, dite_eq_left hx]
      exact f.val.property p' ⟨x,hx⟩
    · have hpx : (p : G) * x ∉ H :=
        fun he => hx ((H.toSubgroup.mul_mem_cancel_left hp).mp he)
      rw [off_subgroup _ _ _ _ _ hpx, off_subgroup _ _ _ _ _ hx, map_zero]
  · intro k x
    obtain ⟨l,hl,he⟩ := k.property
    change (l : G) = (k : G) at he
    rw [← he]
    by_cases hx : x ∈ H
    · rw [value, dite_eq_left (show x * (l : G) ∈ H from H.mul_mem hx l.property), value, dite_eq_left hx]
      exact congrArg (fun F : EquivariantFunctions (P.comap H.toSubgroup.subtype)
        (openSubgroupInducingRepresentation P H σ) => F.val ⟨x,hx⟩) (hK ⟨l,hl⟩)
    · have hxl : x * (l : G) ∉ H :=
        fun h => hx ((H.toSubgroup.mul_mem_cancel_right l.property).mp h)
      rw [off_subgroup _ _ _ _ _ hxl, off_subgroup _ _ _ _ _ hx]

private def inclusion (hP : P ≤ H.toSubgroup) : SectionIntertwiner P H σ where
  toLinearMap :=
    { toFun := extend P H σ hP
      map_add' := by
        intro f g
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change value P H σ (f + g) x = value P H σ f x + value P H σ g x
        by_cases hx : x ∈ H
        · rw [value, value, value, dite_eq_left hx, dite_eq_left hx, dite_eq_left hx]
          rfl
        · rw [value, value, value, dite_eq_right hx, dite_eq_right hx, dite_eq_right hx, add_zero]
      map_smul' := by
        intro z f
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change value P H σ (z • f) x = z • value P H σ f x
        by_cases hx : x ∈ H
        · rw [value, value, dite_eq_left hx, dite_eq_left hx]
          rfl
        · rw [value, value, dite_eq_right hx, dite_eq_right hx, smul_zero] }
  isIntertwining' := by
    intro h
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change value P H σ (smoothInduced _ (openSubgroupInducingRepresentation P H σ) h f) x =
      value P H σ f (x * h)
    by_cases hx : x ∈ H
    · rw [value, dite_eq_left hx, value, dite_eq_left (show x * (h : G) ∈ H from H.mul_mem hx h.property)]
      rfl
    · have hxh : x * (h : G) ∉ H :=
        fun he => hx ((H.toSubgroup.mul_mem_cancel_right h.property).mp he)
      rw [off_subgroup _ _ _ _ _ hx, off_subgroup _ _ _ _ _ hxh]

private theorem recover (ε : G) (hout : ε ∉ H) (hε : ε * ε = 1)
    (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (j : SectionIntertwiner P H σ) (hj : ExtendsInductionByZero P H σ j) :
    RecoversSections P H σ ε j := by
  have out (h : H) : (h : G) * ε ∉ H :=
    fun he => hout ((H.toSubgroup.mul_mem_cancel_left h.property).mp he)
  have flip (x : G) (hx : x ∉ H) : x * ε ∈ H := by
    rcases cover x⁻¹ with h | ⟨k,hk⟩
    · exact False.elim (hx (by simpa using H.inv_mem h))
    · have hi : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right hε
      have hx' := congrArg Inv.inv hk
      rw [inv_inv, mul_inv_rev, hi] at hx'
      rw [hx', mul_assoc, hε, mul_one]
      exact H.inv_mem k.property
  constructor
  · rintro ⟨f,g⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext h
      change eval P σ (j f) h + eval P σ (j g) ((h : G) * ε) = eval _ _ f h
      rw [hj.1, hj.2 g _ (out h), add_zero]
    · apply Subtype.ext
      apply Subtype.ext
      funext h
      change eval P σ (j f) ((h : G) * ε) + eval P σ (j g) ((h : G) * ε * ε) = eval _ _ g h
      rw [hj.2 f _ (out h), zero_add, mul_assoc, hε, mul_one, hj.1]
  · intro F
    apply Subtype.ext
    apply Subtype.ext
    funext x
    let f := openSubgroupInductionRestrict P H σ F
    let g := openSubgroupInductionRestrict P H σ (smoothInduced P σ ε F)
    change eval P σ (j f) x + eval P σ (j g) (x * ε) = eval P σ F x
    by_cases hx : x ∈ H
    · rw [hj.2 g _ (out ⟨x,hx⟩), add_zero]
      exact hj.1 f ⟨x,hx⟩
    · rw [hj.2 f _ hx, zero_add]
      have hg := hj.1 g ⟨x * ε,flip x hx⟩
      change eval P σ (j g) (x * ε) = eval P σ F (x * ε * ε) at hg
      rwa [mul_assoc, hε, mul_one] at hg

end Sections

/-- Explicit decomposition of the ambient smooth induction by the two cosets. -/
theorem twoPieceInduction : TwoPieceInductionStatement.{g,v} := by
  intro G _ _ _ P H ε hP hout hε cover V _ _ σ
  let j := Sections.inclusion P H σ hP
  have hj : ExtendsInductionByZero P H σ j :=
    ⟨Sections.on_subgroup P H σ, Sections.off_subgroup P H σ⟩
  exact ⟨j, hj, Sections.recover P H σ ε hout hε cover j hj⟩

end Langlands.Endoscopy.Tempered
