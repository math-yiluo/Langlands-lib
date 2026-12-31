import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Weak limits in a single coordinate of a weighted product integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open MeasureTheory Function Filter
open scoped Classical Topology CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.SliceLimits

variable {V : Type*} [Fintype V] [DecidableEq V] {Y : V → Type*}
  [∀ v, MeasurableSpace (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, T2Space (Y v)]
  [∀ v, SecondCountableTopology (Y v)] [∀ v, BorelSpace (Y v)] [∀ v, Nonempty (Y v)]
  (dy : ∀ v, Measure (Y v)) [∀ v, SigmaFinite (dy v)] [∀ v, IsFiniteMeasureOnCompacts (dy v)]
  (f : C_c(∀ v, Y v, ℂ))

def joint (w : ∀ v, C(Y v, ℂ)) : ℂ := ∫ y, f y * ∏ v, w v (y v) ∂Measure.pi dy

def moment (v : V) (y : ∀ w, Y w) (u : C(Y v, ℂ)) : ℂ :=
  ∫ z, f (update y v z) * u z ∂dy v

/-- The bound is on integrals of slices, uniformly in the frozen coordinates. -/
def Approaches (v : V) (u : ℕ → C(Y v, ℂ)) (a : C(Y v, ℂ)) : Prop :=
  (∀ y, Tendsto (fun n => moment dy f v y (u n)) atTop (𝓝 (moment dy f v y a))) ∧
    ∃ B : ℝ, ∀ n y, ‖moment dy f v y (u n)‖ ≤ B

private local instance uniqueEq (v : V) : Unique {w : V // w = v} where
  default := ⟨v,rfl⟩
  uniq w := Subtype.ext w.property

private def split (v : V) : (∀ j, Y j) ≃ᵐ Y v × (∀ j : {j : V // j ≠ v}, Y j.val) :=
  (MeasurableEquiv.piEquivPiSubtypeProd Y (fun j => j = v)).trans
    ((MeasurableEquiv.piUnique (fun j : {j : V // j = v} => Y j.val)).prodCongr
      (MeasurableEquiv.refl _))

omit [∀ v, TopologicalSpace (Y v)] [∀ v, T2Space (Y v)] [∀ v, SecondCountableTopology (Y v)]
    [∀ v, BorelSpace (Y v)] [∀ v, Nonempty (Y v)] [∀ v, IsFiniteMeasureOnCompacts (dy v)] in
private theorem preserving (v : V) : MeasurePreserving (split (Y := Y) v) (Measure.pi dy)
    ((dy v).prod (Measure.pi fun j : {j : V // j ≠ v} => dy j.val)) := by
  let m (j : {j : V // j = v}) := dy j.val
  have hπ := congrArg (fun inst : Fintype {j : V // j = v} => @Measure.pi _ _ inst _ m)
    (Subsingleton.elim (Fintype.subtypeEq v) (Subtype.fintype fun j => j = v))
  have hs := measurePreserving_piEquivPiSubtypeProd dy (fun j => j = v)
  rw [← hπ] at hs
  exact (MeasurePreserving.prod (measurePreserving_piUnique m) (MeasurePreserving.id _)).comp hs

variable (w : ∀ v, C(Y v, ℂ)) (v : V)

private def rest (z : (∀ j : {j : V // j ≠ v}, Y j.val)) : ℂ := ∏ j : {j : V // j ≠ v}, w j.val (z j)

private def frozen (z : (∀ j : {j : V // j ≠ v}, Y j.val)) : ∀ j, Y j := (split v).symm (Classical.arbitrary (Y v),z)

private def innerValue (a : C(Y v, ℂ)) (z : (∀ j : {j : V // j ≠ v}, Y j.val)) : ℂ :=
  moment dy f v (frozen v z) a * rest w v z

omit [∀ v, T2Space (Y v)] in
private theorem separate (a : C(Y v, ℂ)) :
    let ν := Measure.pi fun j : {j : V // j ≠ v} => dy j.val
    Integrable (innerValue dy f w v a) ν ∧
      joint dy f (update w v a) = ∫ z, innerValue dy f w v a z ∂ν := by
  let e := split (Y := Y) v
  let W := update w v a
  let F := fun y : ∀ j, Y j => f y * ∏ j, W j (y j)
  have hi : Integrable F (Measure.pi dy) :=
    (f.continuous.mul (continuous_finsetProd _ fun j _ => (W j).continuous.comp (continuous_apply j))).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  have h := (preserving dy v).symm e
  have hm := h.integrable_comp_of_integrable hi
  have he : innerValue dy f w v a = fun z => ∫ t, F (e.symm (t,z)) ∂dy v := by
    funext z
    let y := frozen (Y := Y) v z
    have hy : (e y).2 = z := by simp [y,frozen,e]
    have hu (t : Y v) : e.symm (t,z) = update y v t := by
      apply e.injective
      rw [e.apply_symm_apply]
      refine Prod.ext (update_self v t y).symm ?_
      rw [← hy]
      funext j
      exact (update_of_ne j.property t y).symm
    unfold innerValue moment
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change f (update y v t) * a t * rest w v z = F (e.symm (t,z))
    rw [hu]
    unfold F
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j = v)]
    rw [show Subtype.fintype (fun j => j = v) = Fintype.subtypeEq v from Subsingleton.elim _ _,
      Fintype.prod_unique]
    change _ = _ * (W v (update y v t v) * _)
    rw [update_self,show W v = a from update_self v a w,mul_assoc]
    refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl ?_))
    intro j _
    unfold W
    rw [update_of_ne j.property, update_of_ne j.property]
    exact congrArg (w j.val) (congrFun hy.symm j)
  dsimp only
  rw [he]
  exact ⟨hm.integral_prod_right,(h.integral_comp' F).symm.trans (integral_prod_symm _ hm)⟩

theorem tendsto_update (u : ℕ → C(Y v, ℂ)) (a : C(Y v, ℂ)) (h : Approaches dy f v u a) :
    Tendsto (fun n => joint dy f (update w v (u n))) atTop (𝓝 (joint dy f (update w v a))) := by
  let ν := Measure.pi fun j : {j : V // j ≠ v} => dy j.val
  let p := fun y : ∀ i, Y i => fun j : {j : V // j ≠ v} => y j.val
  let K := p '' tsupport f
  have hk : IsCompact K := f.hasCompactSupport.isCompact.image
    (continuous_pi fun j => continuous_apply j.val)
  obtain ⟨ht,B,hb⟩ := h
  have hr : Continuous (rest w v) := continuous_finsetProd _ fun (j : {j : V // j ≠ v}) _ =>
    (w j.val).continuous.comp (continuous_apply j)
  have hi : Integrable (K.indicator (fun z => B * ‖rest w v z‖)) ν :=
    ((continuous_const.mul hr.norm).continuousOn.integrableOn_compact hk).integrable_indicator
      hk.measurableSet
  simp only [fun a => (separate dy f w v a).2]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (separate dy f w v (u n)).1.aestronglyMeasurable) hi ?_ ?_
  · intro n
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, innerValue, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb n _) (norm_nonneg _)
    have hy : p (frozen v z) = z := congrArg Prod.snd
      ((split (Y := Y) v).apply_symm_apply (Classical.arbitrary (Y v),z))
    have he (t : Y v) : f (update (frozen v z) v t) = 0 := by
      by_contra hn
      apply hz
      refine ⟨_,subset_tsupport f hn,Eq.trans ?_ hy⟩
      funext j
      exact update_of_ne j.property t (frozen v z)
    simp [hz,innerValue,moment,he]
  · exact ae_of_all _ fun z => (ht (frozen v z)).mul tendsto_const_nhds

end Langlands.Stabilization.Ordinary.Spectral.SliceLimits
