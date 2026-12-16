import Langlands.Representation.RealReductive.VoganWeightBound
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Descent for weights up to a group of symmetries -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.WeightCone
universe u i j
variable {H : Type u} [AddCommGroup H] [Module ℂ H] {I : Type i} {J : Type j}
  (E : Submodule ℝ H)

/-- Restrict the real part of a complex linear form to the space of directions. -/
def evalRe : Module.Dual ℂ H →+ Module.Dual ℝ E where
  toFun f := Complex.reLm.comp ((f.restrictScalars ℝ).comp E.subtype)
  map_zero' := by ext; rfl
  map_add' f g := by ext; rfl

/-- Each symmetry of the forms preserves both weight multisets and pulls
back evaluation on a direction to evaluation on another direction. -/
structure OrbitSymmetry (W : Subgroup (Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ H))
    (a : I → Module.Dual ℂ H) (b : J → Module.Dual ℂ H) : Prop where
  first : ∀ w : W, ∃ p : Equiv.Perm I, ∀ i, w.val (a i) = a (p i)
  second : ∀ w : W, ∃ p : Equiv.Perm J, ∀ i, w.val (b i) = b (p i)
  move : ∀ (w : W) (x : E), ∃ y : E, ∀ f, evalRe E (w.val f) x = evalRe E f y

variable {E} {W : Subgroup (Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ H)}
  {a : I → Module.Dual ℂ H} {b : J → Module.Dual ℂ H} [Fintype I] [Fintype J]

private theorem gauge_move {x y : E} {w : W}
    (h : ∀ f, evalRe E (w.val f) x = evalRe E f y)
    (hp : ∃ p : Equiv.Perm I, ∀ i, w.val (a i) = a (p i)) :
    gauge (evalRe E ∘ a) x = gauge (evalRe E ∘ a) y := by
  obtain ⟨p,hp⟩ := hp
  unfold gauge
  rw [← Equiv.sum_comp p (fun i => max ((evalRe E ∘ a) i x) 0)]
  simp only [Function.comp_apply,← hp,h]

namespace OrbitSymmetry
variable (S : OrbitSymmetry E W a b)
include S

/-- Every direction for the original form comes from one for its translate
with both gauges unchanged. -/
theorem reverse_move (w : W) (y : E) :
    ∃ x : E, (∀ f, evalRe E (w.val f) x = evalRe E f y) ∧
      gauge (evalRe E ∘ a) x = gauge (evalRe E ∘ a) y ∧
      gauge (evalRe E ∘ b) x = gauge (evalRe E ∘ b) y := by
  obtain ⟨x,hx⟩ := S.move w⁻¹ y
  refine ⟨x,?_,(gauge_move hx (S.first _)).symm,(gauge_move hx (S.second _)).symm⟩
  intro f
  exact (hx (w.val f)).symm.trans (congrArg (fun g => evalRe E g y)
    (w.val.symm_apply_apply f))

/-- Descent may be checked just at the given forms if the shifted form
belongs to the orbit of the family. -/
theorem exists_bounded (hp : ∀ x : E, x ≠ 0 →
      0 < gauge (evalRe E ∘ a) x + gauge (evalRe E ∘ b) x)
    {M : Set (Module.Dual ℂ H)} (hM : M.Nonempty)
    {τ : Equiv.Perm J} (hτ : ∀ i, b (τ i) = - b i)
    (step : ∀ f ∈ M, ∀ D x, Maximizer (evalRe E ∘ a) (evalRe E ∘ b) (evalRe E f) D x →
      gauge (evalRe E ∘ a) x + gauge (evalRe E ∘ b) x = 1 →
      ∃ T : Finset J, T.Nonempty ∧ (∀ i ∈ T, evalRe E (b i) x < 0) ∧
        ∃ g ∈ M, ∃ w : W, w.val g = f + ∑ i ∈ T, b i) :
    ∃ f ∈ M, ∀ x, evalRe E f x ≤ gauge (evalRe E ∘ b) x / 2 := by
  let N := {l | ∃ f ∈ M, ∃ w : W, evalRe E (w.val f) = l}
  obtain ⟨g,hg⟩ := hM
  have hn : N.Nonempty := ⟨_,g,hg,1,rfl⟩
  have ht (i : J) : (evalRe E ∘ b) (τ i) = - (evalRe E ∘ b) i := by
    simp only [Function.comp_apply,hτ,map_neg]
  suffices ∃ l ∈ N, ∀ x, l x ≤ gauge (evalRe E ∘ b) x / 2 by
    obtain ⟨_,⟨f,hf,w,rfl⟩,h⟩ := this
    refine ⟨f,hf,fun y => ?_⟩
    obtain ⟨x,hx,_,hb⟩ := S.reverse_move w y
    rw [← hx,← hb]
    exact h x
  apply WeightCone.exists_bounded hp hn ht
  rintro _ ⟨f,hf,w,rfl⟩ D x hm hx
  obtain ⟨y,hy⟩ := S.move w x
  have ha := gauge_move hy (S.first w)
  have hb := gauge_move hy (S.second w)
  have h : Maximizer (evalRe E ∘ a) (evalRe E ∘ b) (evalRe E f) D y := by
    refine ⟨hm.pos,fun z => ?_,?_⟩
    · obtain ⟨t,ht,hat,hbt⟩ := S.reverse_move w z
      rw [← ht,← hat,← hbt]
      exact hm.bound t
    · rw [← hy,← ha,← hb]
      exact hm.attain
  rw [ha,hb] at hx
  obtain ⟨T,hT,hneg,f',hf',w',hw'⟩ := step f hf D y h hx
  obtain ⟨p,hp⟩ := S.second w
  refine ⟨T.map p.toEmbedding,hT.map,?_,f',hf',w*w',?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    change evalRe E (b (p j)) x < 0
    rw [← hp,hy]
    exact hneg j hj
  · change evalRe E (w.val (w'.val f')) = _
    simp only [hw',map_add,map_sum,hp,Finset.sum_map,Equiv.coe_toEmbedding,Function.comp_apply]

end OrbitSymmetry
end Langlands.RealReductive.VoganLieResolution.WeightCone
