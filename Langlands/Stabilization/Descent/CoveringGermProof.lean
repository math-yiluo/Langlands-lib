import Langlands.Stabilization.Descent.CoveringGerm

/-! # Detecting stable vanishing germs in a finite sum of product tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Nonstandard Nonstandard.Local Endoscopy.Weighted.OrbitalGerm Filter
open scoped Classical _root_.Topology Nonstandard.Local

universe u

namespace CoveringGerm

/-- Replace one regular orbital form at a time. The test at the chosen place
combines all the summands before applying the local vanishing criterion. -/
private theorem substitute {I J : Type} [Fintype I] [Fintype J]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    {R : I → Type} (S : ∀ i, Set (R i)) (l : ∀ i, R i → X i →ₗ[ℂ] ℂ)
    (d : ∀ i, X i →ₗ[ℂ] ℂ) (b : J → ℂ) (f : J → ∀ i, X i)
    (hd : ∀ i t, (∀ r ∈ S i, l i r t = 0) → d i t = 0)
    (hz : ∀ r : ∀ i, R i, (∀ i, r i ∈ S i) → ∑ j, b j * ∏ i, l i (r i) (f j i) = 0) :
    ∑ j, b j * ∏ i, d i (f j i) = 0 := by
  -- On `s` we have already replaced the orbital forms by the desired functionals.
  have aux (s : Finset I) : ∀ g : ∀ i, X i →ₗ[ℂ] ℂ,
      (∀ i ∈ s, g i = d i) → (∀ i ∉ s, ∃ r ∈ S i, g i = l i r) →
      ∑ j, b j * ∏ i, g i (f j i) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro g _ hg
      choose r hr he using fun i => hg i (Finset.notMem_empty _)
      rw [show g = fun i => l i (r i) from funext he]
      exact hz r hr
    | @insert a s ha ih =>
      intro g hg ho
      let t := ∑ j, (b j * ∏ i ∈ Finset.univ.erase a, g i (f j i)) • f j a
      have slice (k : ∀ i, X i →ₗ[ℂ] ℂ) (hk : ∀ i, i ≠ a → k i = g i) :
          k a t = ∑ j, b j * ∏ i, k i (f j i) := by
        simp only [t, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), mul_assoc]
        congr 2
        exact Finset.prod_congr rfl fun i hi => by rw [hk i (Finset.mem_erase.mp hi).1]
      rw [← slice g (fun _ _ => rfl), hg a (Finset.mem_insert_self _ _)]
      apply hd a
      intro r hr
      let k := Function.update g a (l a r)
      have hk : ∀ i, i ≠ a → k i = g i := fun i h => Function.update_of_ne h _ _
      have hka : k a = l a r := Function.update_self _ _ _
      rw [← hka, slice k hk]
      refine ih k (fun i hi => ?_) (fun i hi => ?_)
      · rw [hk i (fun h => ha (h ▸ hi)), hg i (Finset.mem_insert_of_mem hi)]
      · by_cases h : i = a
        · subst i
          exact ⟨r, hr, hka⟩
        · rw [hk i h]
          exact ho i (by simp [h, hi])
  exact aux Finset.univ d (fun _ _ => rfl) fun i hi => False.elim (hi (Finset.mem_univ i))

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {P Q : Pins V}

/-- A test vanishing on the chosen rows matches the zero test near zero. -/
private theorem local_zero (hg : NonstandardGermStatement) (D : Nonstandard.Comparison P Q)
    (j : D.Maps) (hl : D.LocalConditions) (hj : D.Identifies j) (a : V)
    {S : Set (D.data a).left.Index} (hS : NearZero D a S) (d : nilSpaces D.first a)
    (t : tests (P a)) (ht : ∀ r ∈ S, (D.data a).left.orbital r t = 0) :
    d.val ((D.data a).left.classOf t) = 0 := by
  obtain ⟨p, q, hp, hs⟩ := hS
  have hm : (D.data a).MatchesNear p q t 0 := by
    filter_upwards [hs] with c hc
    intro r hr
    erw [ht r (hc r hr), map_zero]
  have h := ((hg F a.val _ _ _ _ _ (D.data a) p q hp).2 (hl.transfer a).1 (j a) (hj a)
    t 0).mp hm d
  erw [map_zero] at h
  exact h

/-- Pass from local functionals to arbitrary tensors by linearity in the tensor. -/
private theorem pairing (hg : NonstandardGermStatement) (D : Nonstandard.Comparison P Q)
    (j : D.Maps) (hl : D.LocalConditions) (hj : D.Identifies j)
    {J : Type} [Fintype J] (b : J → ℂ) (f : J → TestFamily P)
    (hz : ZeroRows D b f) (x : NilTensor D.first) :
    ∑ k, b k * productEvaluation (spaces D.first) (nilSpaces D.first) (f k) x = 0 := by
  obtain ⟨S, hS, hzero⟩ := hz
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c d =>
    have hr := substitute (X := fun a => ↥(tests (P a))) S (fun a => (D.data a).left.orbital)
      (fun a => (d a).val.comp (D.data a).left.classOf) b f
      (fun a => local_zero hg D j hl hj a (hS a) (d a)) hzero
    have hpair (k : J) : productEvaluation (spaces D.first) (nilSpaces D.first) (f k)
        (PiTensorProduct.tprod ℂ d) = ∏ a, (d a).val ((D.data a).left.classOf (f k a)) := by
      rw [productEvaluation, LinearMap.flip_apply, LinearMap.comp_apply,
        PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply]
      rfl
    simp only [map_smul, smul_eq_mul, hpair]
    simp only [mul_left_comm (b _) c, ← Finset.mul_sum]
    exact mul_eq_zero_of_right c hr
  | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]

variable {M : Presentations.{u}} {n : ℕ} (r : M.Row V)
  {L : Filter r.model.U.input.stable.Index}

/-- The expansion splits the chart value into a tensor pairing and a remainder
with zero exponential germ. -/
private theorem vanishes_on_raw (hg : NonstandardGermStatement) (hb : M.Below n)
    (hlt : inductionBound r.T < n) (he : Expands r L)
    (φ : r.model.U.input.ordinary.Test)
    (hφ : r.model.U.input.stable.classOf (r.model.U.input.ordinary.classOf φ) ∈
      vanishing r.model.U.input.stable L) : r.model.C.value r.model.D.dg φ = 0 := by
  have hc : r.model.D.Correspond r.model.C r.model.E := hb F r.G r.H r.T hlt V r.good
  obtain ⟨j, x, hj, hx, _⟩ := hc
  obtain ⟨J, _, b, f, g, hext, hrest, hz⟩ := he φ hφ
  have hr := r.model.source.supported _ hrest
  have hval : r.model.C.value r.model.D.dg (φ - ∑ k, b k • g k) = 0 := by
    change CoveringSpecialization.volume r *
      r.model.U.unipotent (r.model.U.input.ordinary.classOf _) = 0
    rw [hr, mul_zero]
  rw [map_sub, sub_eq_zero, map_sum] at hval
  rw [hval, ← pairing hg r.model.D j r.model.localData hj b f hz x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, hx _ _ (hext k)]

private theorem vanishes_on_quotient (hg : NonstandardGermStatement) (hb : M.Below n)
    (hlt : inductionBound r.T < n) (he : Expands r L)
    (t : r.model.U.input.ordinary.Q)
    (ht : r.model.U.input.stable.classOf t ∈ vanishing r.model.U.input.stable L) :
    CoveringSpecialization.volume r * r.model.U.unipotent t = 0 := by
  obtain ⟨φ, rfl⟩ := r.model.U.input.ordinary.kernel.mkQ_surjective t
  exact vanishes_on_raw r hg hb hlt he φ ht

private theorem lifted (y : r.model.U.input.stable.Q) :
    r.model.U.input.stable.classOf (r.model.U.input.lift.val y) = y :=
  DFunLike.congr_fun r.model.U.input.lift.property y

end CoveringGerm

open CoveringGerm

/-- Use the strict nonstandard premise to obtain both chart identities. -/
theorem coveringGerm : CoveringGermStatement.{u} := by
  intro hg
  refine ⟨fun D j hl hj _ _ b f => pairing hg D j hl hj b f, ?_⟩
  intro M n hb F _ _ V r hlt L he
  constructor
  · apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    apply vanishes_on_quotient r hg hb hlt he (r.model.U.input.lift.val y)
    erw [lifted]
    exact hy
  · -- The difference of two lifts of the same stable class projects to zero.
    apply LinearMap.ext
    intro φ
    let t := r.model.U.input.ordinary.classOf φ
    let y := r.model.U.input.stable.classOf t
    have hv := vanishes_on_quotient r hg hb hlt he (r.model.U.input.lift.val y - t) (by
      erw [map_sub, lifted]
      exact (show y - y ∈ vanishing r.model.U.input.stable L by
        rw [sub_self]
        exact Submodule.zero_mem _))
    erw [map_sub, mul_sub, sub_eq_zero] at hv
    exact hv

end Langlands.Stabilization.Descent
