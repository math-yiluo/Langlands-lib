import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.FacetVertexProof
import Langlands.Endoscopy.Weighted.FacetPullback
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent

/-! # Shifting the origin of a chart by a torus point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme.EquivariantCharacterValueDescent

universe i x y r u

/-- Tame root values have a representative tame on the full character lattice. -/
theorem exists_tamePoint_of_tame_roots {D : BasedDatum.{i,x,y}} {R : Set D.I}
    {v : ToralPoint D ℚ} {N p : ℕ} (hp : WaldspurgerGood N p)
    (hr : Module.finrank ℤ D.X ≤ N) (ht : ∀ a : R, ¬ p ∣ (v (D.datum.root a)).den) :
    ∃ w : ToralPoint D ℚ, TamePoint p w ∧ ∀ a : R, w (D.datum.root a) = v (D.datum.root a) := by
  classical
  let := Fintype.ofFinite R
  let d := fun a : R => (v (D.datum.root a)).den
  let e := ∏ a, d a
  have he : 0 < e := Finset.prod_pos fun a _ => Rat.den_pos _
  have hpe : ¬ p ∣ e := by
    intro h
    obtain ⟨a, -, ha⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp h
    exact ht a ha
  have hz : OnGrid e 0 := ⟨0, by simp⟩
  have hgrid (a : R) : OnGrid e (v (D.datum.root a)) := by
    have hd : d a ∣ e := Finset.dvd_prod_of_mem d (Finset.mem_univ a)
    exact OnGrid.mono ⟨_, Rat.mul_den_eq_num _⟩ hd
  have hv : IsVertex (cuts R) e (v, 0) := by
    intro w hw j
    apply hw j
    cases j with
    | none => exact hz
    | some a => exact hz.sub (hgrid a)
  exact (tameVertex hp hr he hpe R v 0 hv).2

private theorem power_congr {k : Type r} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {s t : ℚ}
    {hs : ¬ ringChar k ∣ s.den} {ht : ¬ ringChar k ∣ t.den} (h : s = t) :
    B.power s hs = B.power t ht := by
  subst t
  rfl

/-- The chosen powers on the roots are the values of a single torus point. -/
theorem shiftExistence : ShiftExistenceStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C v N hp hr ht
  obtain ⟨w, hw, heq⟩ := exists_tamePoint_of_tame_roots hp hr ht
  let f : D.X →+ Additive (SeparableClosure F)ˣ := AddMonoidHom.mk'
    (fun χ => Additive.ofMul (Units.mk0 (B.power (w χ) (hw χ)) (B.power_ne_zero _ _)))
    fun χ ψ => by
      apply Additive.toMul.injective
      apply Units.ext
      exact (power_congr (B := B) (hs := hw (χ + ψ)) (map_add w χ ψ)).trans
        (B.power_add (hw χ) (hw ψ))
  obtain ⟨h, hh⟩ := exists_characterValue_eq C.p.isSplitTorus
    (f.comp C.L.weight.symm.toLinearMap.toAddMonoidHom)
  refine ⟨h, fun a => ⟨ht a, ?_⟩⟩
  refine (congrArg Units.val (hh (C.L.weight (D.datum.root a)))).trans ?_
  change ((f (C.L.weight.symm (C.L.weight (D.datum.root a)))).toMul : SeparableClosure F) = _
  rw [C.L.weight.symm_apply_apply]
  exact power_congr (hs := hw _) (heq a)

end Langlands.Endoscopy.Weighted.Facet
