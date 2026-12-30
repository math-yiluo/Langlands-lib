import Langlands.Endoscopy.Weighted.FacetIwahoriMotion

/-! # Splitting a motion at the special point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {w : D.X ≃ₗ[ℤ] D.X}

namespace Transport

private theorem linearPart_of_mem {n : Equiv.Perm (ToralPoint D ℚ)} (hn : n ∈ t.iwahoriWeyl v₀) :
    ∃ w ∈ t.linearWeyl, ∀ v z, t.Position v → t.Position z →
      n v - n z = toralMotion w (v - z) := by
  induction hn using Subgroup.closure_induction with
  | mem n hn =>
    obtain ⟨-, w, hw, l, -, he⟩ := hn
    refine ⟨w, hw, fun v z hv hz => ?_⟩
    rw [he _ hv, he _ hz, weylMotion_apply, weylMotion_apply]
    simp only [map_sub]
    abel
  | one => exact ⟨1, ⟨(leviWeyl D R).one_mem, fun _ => Iff.rfl⟩, fun _ _ _ _ => rfl⟩
  | mul a b _ hb ha' hb' =>
    obtain ⟨w, hw, ew⟩ := ha'
    obtain ⟨u, hu, eu⟩ := hb'
    refine ⟨w * u, ⟨(leviWeyl D R).mul_mem hw.1 hu.1, fun z =>
      (hw.2 (toralMotion u z)).trans (hu.2 z)⟩, fun v z hv hz => ?_⟩
    change a (b v) - a (b z) = _
    exact (ew _ _ (position_iwahoriWeyl (v₀ := v₀) ⟨b, hb⟩ hv)
      (position_iwahoriWeyl (v₀ := v₀) ⟨b, hb⟩ hz)).trans
        (congrArg (toralMotion w) (eu _ _ hv hz))
  | inv a ha ha' =>
    obtain ⟨w, hw, ew⟩ := ha'
    refine ⟨w.symm, symm_mem_linearWeyl hw, fun v z hv hz => ?_⟩
    have he := ew _ _ (position_iwahoriWeyl (⟨a, ha⟩ : t.iwahoriWeyl v₀)⁻¹ hv)
      (position_iwahoriWeyl (⟨a, ha⟩ : t.iwahoriWeyl v₀)⁻¹ hz)
    change a (a.symm v) - a (a.symm z) = toralMotion w (a.symm v - a.symm z) at he
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    exact (toralMotion w).eq_symm_apply.mpr he.symm

/-- A single Weyl element describes the action on all differences of positions. -/
theorem iwahoriWeyl_linearPart (n : t.iwahoriWeyl v₀) :
    ∃ w ∈ t.linearWeyl, ∀ v z, t.Position v → t.Position z →
      n.val v - n.val z = toralMotion w (v - z) :=
  linearPart_of_mem n.property

private theorem translations_zero : (0 : ToralPoint D ℚ) ∈ t.translations := by
  refine ⟨fun _ _ => rfl, 0, fun τ => ?_, fun χ _ _ => ?_⟩
  · simp
  · simp

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P}

namespace Chart.Realizes

/-- Extend a linear part about `v₀` by the identity off the positions. -/
theorem exists_spherical_motion (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hw : w ∈ t.linearWeyl) : ∃ p : t.iwahoriWeyl v₀, p.val v₀ = v₀ ∧
      ∀ v, t.Position v → p.val v = weylMotion v₀ w v := by
  classical
  let f (u : D.X ≃ₗ[ℤ] D.X) (v : ToralPoint D ℚ) := if t.Position v then weylMotion v₀ u v else v
  have hf (u : D.X ≃ₗ[ℤ] D.X) (hu : u ∈ t.linearWeyl) : Function.LeftInverse (f u.symm) (f u) := by
    intro v
    by_cases hv : t.Position v
    · simp only [f, ite_eq_left hv, ite_eq_left (ht.position_weylMotion h₀ hu hv)]
      rw [weylMotion_apply, weylMotion_apply, add_sub_cancel_left]
      change v₀ + (toralMotion u).symm (toralMotion u (v - v₀)) = v
      rw [LinearEquiv.symm_apply_apply]
      abel
    · simp [f, hv]
  let p : Equiv.Perm (ToralPoint D ℚ) :=
    ⟨f w, f w.symm, hf w hw, hf w.symm (Transport.symm_mem_linearWeyl hw)⟩
  have he : ∀ v, t.Position v → p v = weylMotion v₀ w v := fun _ hv => ite_eq_left hv
  have hp : p ∈ t.iwahoriWeyl v₀ := by
    apply Subgroup.subset_closure
    exact ⟨fun _ hv => ite_eq_right hv, w, hw, 0, Transport.translations_zero,
      fun v hv => (he v hv).trans (add_zero _).symm⟩
  refine ⟨⟨p, hp⟩, ?_, he⟩
  change p v₀ = v₀
  rw [he _ h₀, weylMotion_apply, sub_self, map_zero, add_zero]

/-- Factor a reduced normalizer element as a translation followed in the product by
an element of the spherical subgroup. The translation vector is its displacement at `v₀`. -/
theorem translation_mul_spherical (ht : C.Realizes t) (h₀ : t.Position v₀)
    (n : t.iwahoriWeyl v₀) : ∃ a p : t.iwahoriWeyl v₀,
      t.IsTranslation a.val (n.val v₀ - v₀) ∧ n = a * p ∧ p.val v₀ = v₀ := by
  obtain ⟨w, hw, ew⟩ := Transport.iwahoriWeyl_linearPart n
  obtain ⟨p, hp, ep⟩ := ht.exists_spherical_motion h₀ hw
  refine ⟨n * p⁻¹, p, ?_, by simp, hp⟩
  intro v hv
  have hv' : t.Position (p.val.symm v) := Transport.position_iwahoriWeyl p⁻¹ hv
  have e := ep _ hv'
  change p.val (p.val.symm v) = weylMotion v₀ w (p.val.symm v) at e
  rw [Equiv.apply_symm_apply, weylMotion_apply, ← ew _ _ hv' h₀] at e
  change n.val (p.val.symm v) = v + (n.val v₀ - v₀)
  conv_rhs => lhs; rw [e]
  abel

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
