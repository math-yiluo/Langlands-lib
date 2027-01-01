import Langlands.Stabilization.Descent.NonstandardGerm
import Langlands.Endoscopy.SimultaneousTransferQuotient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Detection of matching germs by the nilpotent dual -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.Nonstandard MeasureTheory
open Endoscopy.SimultaneousTransfer Filter
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie ContDiff _root_.Topology
open scoped _root_.CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
  {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B}

namespace Data

variable (D : Data T dg dh) (p : NilParameter A) (q : NilParameter B)

private theorem eval_mul (r : Row T dg dh) (f g : tests B) (z : ℂ)
    (h : ∀ i (x : rationalPoints B.group), g.val (x • r.right.point i) =
      z * f.val (x • r.right.point i)) :
    D.right.eval r (D.right.classOf g) = z * D.right.eval r (D.right.classOf f) := by
  change r.right.form (D.second r) g = z * r.right.form (D.second r) f
  rw [Family.form, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ActionOrbital.orbitFunction (rationalPoints B.group) (r.right.point i) g.val =
      fun y => z * ActionOrbital.orbitFunction (rationalPoints B.group) (r.right.point i)
        f.val y := by
    funext y
    induction y using Quotient.inductionOn with
    | h x => exact h i x⁻¹
  change (r.right.orbit i).value g = z * (r.right.orbit i).value f
  unfold Orbit.value ActionOrbital.orbitalIntegral
  rw [he, integral_const_mul, mul_left_comm]

private theorem off_mem (g : tests B) (hg : Disjoint (tsupport g.val) (nilCone B)) :
    D.right.classOf g ∈ D.germKernel p q := by
  have hk : IsCompact (tsupport g.val) := g.property.2
  have hn : 0 ∉ q.val '' tsupport g.val := by
    rintro ⟨X, hX, hx⟩
    exact Set.disjoint_left.mp hg hX ((q.vanishes X).mp hx)
  filter_upwards [(hk.image q.continuous).isClosed.isOpen_compl.mem_nhds hn] with c hc
  intro r hr
  refine (D.eval_mul r g g 0 ?_).trans (zero_mul _)
  intro i x
  rw [zero_mul]
  by_contra h
  exact hc ⟨_, subset_tsupport _ h, hr.2 i x⟩

private theorem smooth_product {u w : B.lie → ℂ} (hu : u ∈ smooth v B) (hw : w ∈ smooth v B) :
    u * w ∈ smooth v B := by
  cases v with
  | inl _ => exact fun n x h => (hu n x h).mul (hw n x h)
  | inr _ => exact IsLocallyConstant.comp₂ hu hw (· * ·)

private theorem representative (hpq : CommonParameter T dg dh p q)
    {x : D.right.Q} (hx : x ∈ D.germKernel p q) :
    ∃ g : tests B, Disjoint (tsupport g.val) (nilCone B) ∧ D.right.classOf g = x := by
  obtain ⟨f, rfl⟩ := D.right.kernel.mkQ_surjective x
  change ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c →
    D.right.eval r (D.right.classOf f) = 0 at hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hx
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let χ := fun t : ℝ => 1 - (b t : ℂ)
  have hs : ContDiff ℝ ∞ χ := contDiff_const.sub (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 0 := by
    filter_upwards [b.eventuallyEq_one] with t ht
    change b t = 1 at ht
    simp [χ, ht]
  let g : tests B := ⟨(χ ∘ q.val) * f.val,
    smooth_product (q.pullback χ hs hn) f.property.1, f.property.2.mul_left⟩
  refine ⟨g, Set.disjoint_left.mpr ?_, (orbitalQuotient D.right).2 _ _ ?_⟩
  · intro X hX hnil
    have hχ : ∀ᶠ t in 𝓝 (q.val X), χ t = 0 := (q.vanishes X).mpr hnil |>.symm ▸ hn
    apply (show X ∉ tsupport g.val from ?_) hX
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [q.continuous.continuousAt.eventually hχ] with Y hY
    change χ (q.val Y) * f.val Y = 0
    rw [hY, zero_mul]
  · intro r
    obtain ⟨c, hc⟩ := hpq r
    refine (D.eval_mul r f g (χ c) ?_).trans ?_
    · intro i y
      change χ (q.val (y • r.right.point i)) * _ = _
      rw [hc.2 i y]
    · change _ = D.right.eval r (D.right.classOf f)
      rcases lt_or_ge (dist c 0) ε with h | h
      · rw [hball (Metric.mem_ball.mpr h) r hc, mul_zero]
      · simp [χ, b.zero_of_le_dist h]

theorem germ_annihilator (hpq : CommonParameter T dg dh p q) :
    (D.germKernel p q).dualAnnihilator = nilDual (A := B) D.right.classOf := by
  ext d
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h g hg => h _ (D.off_mem p q g hg)
  · intro hd x hx
    obtain ⟨g, hg, rfl⟩ := D.representative p q hpq hx
    exact hd g hg

theorem matchesNear_iff (hpq : CommonParameter T dg dh p q)
    (ht : ∀ f, ∃ g, Matches T dg dh f g) {e} (he : D.NilIdentifies e)
    (f : tests A) (g : tests B) :
    D.MatchesNear p q f g ↔ ∀ d : nilDual (A := A) D.left.classOf,
      d.val (D.left.classOf f) = (e d).val (D.right.classOf g) := by
  obtain ⟨w, hw⟩ := ht f
  have hm (r : Row T dg dh) : D.left.orbital r f = D.right.orbital r w := by
    change r.left.form (D.first r) f = r.right.form (D.second r) w
    simpa only [Family.form, LinearMap.sum_apply, Orbit.form, LinearMap.coe_mk,
      AddHom.coe_mk, Family.sum] using hw r
  have hx : D.MatchesNear p q f g ↔
      D.right.classOf w - D.right.classOf g ∈ D.germKernel p q := by
    constructor
    · intro h
      filter_upwards [h] with c hc
      intro r hr
      rw [map_sub, sub_eq_zero]
      exact (hm r).symm.trans (hc r hr)
    · intro h
      filter_upwards [h] with c hc
      intro r hr
      refine (hm r).trans ?_
      have hh := hc r hr
      rw [map_sub, sub_eq_zero] at hh
      exact hh
  rw [hx, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff, D.germ_annihilator p q hpq]
  constructor
  · intro h d
    refine (he d f w hw).trans ?_
    exact sub_eq_zero.mp ((map_sub (e d).val _ _).symm.trans (h _ (e d).property))
  · intro h d hd
    obtain ⟨x, hx⟩ := e.surjective ⟨d, hd⟩
    rw [map_sub, sub_eq_zero]
    have hh := (he x f w hw).symm.trans (h x)
    rw [hx] at hh
    exact hh

end Data

theorem nonstandardGerm : NonstandardGermStatement := by
  intro F _ _ v A B T dg dh D p q hpq
  exact ⟨D.germ_annihilator p q hpq, fun ht _ he => D.matchesNear_iff p q hpq ht he⟩

end Langlands.Stabilization.Descent.Nonstandard.Local
