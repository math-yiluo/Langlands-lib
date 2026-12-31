import Langlands.Endoscopy.Weighted.FacetHeckeHeightRay

/-! # The parabolic comparison at a twisted alcove -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 15000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {t : Transport R k} {v v₀ p c₀ : ToralPoint D ℚ} {W : Words I} {N : ℕ}
  {n : t.iwahoriWeyl v₀}

/-- A lift maps incident pairs to incident pairs. -/
theorem Chart.Lifts.inClosure_image {g : rationalPoints C.G} (hg : C.Lifts t n g)
    (ht : C.Realizes t) (hv : t.Position v) (hp : t.Position p) (hc : t.InClosure v p) :
    t.InClosure (n.val v) (n.val p) := by
  intro H hH z hz hZ
  rw [← Transport.iwahoriWeyl_image_segment n hv hp] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact congrArg n.val (hc _ (hg.inverse.isWall_image ht ht.coordinates hH) y hy
    ⟨n.val y, hZ, n.val.symm_apply_apply y⟩)

/-- The image of a twisted alcove faces the direction of the base chamber
on all negative roots occurring at the image position. -/
theorem Chart.Lifts.negative_of_twisted {g : rationalPoints C.G} (hg : C.Lifts t n g)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hc : t.Position c₀) (hv : t.Position v) (hp : t.TwistedAlcove v₀ c₀ n v p)
    (j : R) (hj : t.Occurs (n.val v) 0 j) (hneg : (c₀ - v₀) (D.datum.root j) < 0) :
    (n.val p - n.val v) (D.datum.root j) < 0 := by
  have hv' := Transport.position_iwahoriWeyl n hv
  obtain ⟨a, ha, ha'⟩ := hj.exists_opposite hN hD hw ht hv'
  have hpos : 0 < (c₀ - v₀) (D.datum.root a) := by
    rw [ha, map_neg]
    exact neg_pos.mpr hneg
  have hne : ∃ y, t.Position y ∧ y (D.datum.root a) ≠ n.val v (D.datum.root a) := by
    rw [LinearMap.sub_apply] at hpos
    by_cases h : c₀ (D.datum.root a) = n.val v (D.datum.root a)
    · exact ⟨v₀, h₀, by linarith⟩
    · exact ⟨c₀, hc, h⟩
  obtain ⟨τ, hτ⟩ := hg.inverse.sends ht ht.coordinates hv'
  obtain ⟨b, hb, he⟩ := Transport.Sends.exists_root (τ := τ) hτ hv' ha' hne
  change t.Occurs (n.val.symm (n.val v)) 0 b at hb
  rw [Equiv.symm_apply_apply] at hb
  have hbc := he c₀ hc
  have hb₀ := he v₀ h₀
  have hbpos : 0 < (n.val.symm c₀ - n.val.symm v₀) (D.datum.root b) := by
    change (n.val.symm c₀ - n.val.symm (n.val v)) (D.datum.root b) = _ at hbc
    change (n.val.symm v₀ - n.val.symm (n.val v)) (D.datum.root b) = _ at hb₀
    simp only [LinearMap.sub_apply] at hbc hb₀ hpos ⊢
    linarith
  have hbp := (hp.2.2 b hb).mpr hbpos
  have hep := he (n.val p) (Transport.position_iwahoriWeyl n hp.1.1)
  change (n.val.symm (n.val p) - n.val.symm (n.val v)) (D.datum.root b) = _ at hep
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ha, map_neg] at hep
  linarith

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

/-- After left translation by the lift of `n`, each element of the twisted
alcove fixer can be replaced by a grade kernel element for all heights. -/
theorem Inherited.Parabolic.twisted_grade_move (J : Y.Parabolic T q) (U : Y.At Z)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hLift : ∀ m : t.iwahoriWeyl v₀, ∃ y, Y.C.Lifts t m y)
    (hind : ∀ (m : t.iwahoriWeyl v₀) y, Y.C.Lifts t m y →
      (((Y.C.alcoveFixer t c₀).map (MulAut.conj y).toMonoidHom).relIndex
        (Y.C.alcoveFixer t c₀) : ℝ) = t.param c₀ m)
    (h₀ : t.Position v₀) (hc : t.Adapted v₀ c₀ q) (hv : t.Position v)
    {g : rationalPoints Y.C.G} (hg : Y.C.Lifts t n g) (hp : t.TwistedAlcove v₀ c₀ n v p)
    {b : t.iwahoriWeyl v₀} (hbp : t.SameAlcove (b.val c₀) p)
    {i : rationalPoints Y.C.G} (hi : i ∈ Y.C.alcoveFixer t p) :
    ∃ k ∈ U.gradeKernel, ∀ x, J.heightVector (g * (i * x)) = J.heightVector (g * (k * x)) := by
  have hp' := (hg.regular_iff Y.realizes Y.f hp.1.1).mpr hp.1
  have hv' := Transport.position_iwahoriWeyl n hv
  have hinc := hg.inClosure_image Y.realizes hv hp.1.1 hp.2.1
  have hi' := (hg.conj_mem_alcoveFixer_iff Y.realizes Y.f hp.1.1 hp'.1 hp'.sameAlcove i).mpr hi
  have hbp' : t.SameAlcove ((n * b).val c₀) (n.val p) :=
    (hg.sameAlcove_iff Y.realizes Y.f (Transport.position_iwahoriWeyl b hc.1.1) hp.1.1).mpr hbp
  have hdir := hg.negative_of_twisted hN hD Y.words Y.realizes h₀ hc.1.1 hv hp
  obtain ⟨k, hk, he⟩ := J.heightVector_grade_move hN hD hLift hind hc hv' hp' hinc hbp' hdir hi'
  rw [U.gradeKernel_eq_coordinates hv]
  refine ⟨g⁻¹ * k * g, ?_, fun x => ?_⟩
  · simpa only [inv_inv] using (hg v hv).symm.conjugate_gradeKernel Y.f
      (fun d => Y.realizes.leading_range d hv' Y.f) (fun d => Y.realizes.leading_range d hv Y.f) hk
  · simpa [mul_assoc] using he (g * x)

end Langlands.Endoscopy.Weighted.Facet
