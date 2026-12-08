import Langlands.Representation.RealReductive.UnitaryCartan
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.GroupTheory.Perm.Fin

/-! # The collision derivatives of the unitary Vandermonde -/

open Filter Set Function
open scoped ContDiff Topology

noncomputable section

namespace Langlands.RealReductive

section ProductDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem iteratedFDeriv_mul_eq_zero_of_orders {f g : E → ℂ} {x : E} {a b k : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hfa : ∀ j < a, iteratedFDeriv ℝ j f x = 0)
    (hgb : ∀ j < b, iteratedFDeriv ℝ j g x = 0) (hk : k < a + b) :
    iteratedFDeriv ℝ k (fun y => f y * g y) x = 0 := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := norm_iteratedFDerivWithin_mul_le (hfs.mono (hu.trans Set.inter_subset_left))
    (hgt.mono (hu.trans Set.inter_subset_right)) huo.uniqueDiffOn hxu (n := k) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ huo hxu] at h
  have hsum : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
      ‖iteratedFDeriv ℝ (k - j) g x‖) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    by_cases hja : j < a
    · simp [hfa j hja]
    · have hkb : k - j < b := by omega
      simp [hgb _ hkb]
  exact norm_le_zero_iff.mp (h.trans_eq hsum)

private theorem iteratedFDeriv_mul_of_lower_eq_zero {f g : E → ℂ} {x : E} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hzero : ∀ j < m, iteratedFDeriv ℝ j f x = 0) (v : Fin m → E) :
    iteratedFDeriv ℝ m (fun y => f y * g y) x v = iteratedFDeriv ℝ m f x v * g x := by
  let r : E → ℂ := fun y => g y - g x
  have hr : ContDiffAt ℝ ∞ r x := hg.sub contDiffAt_const
  have hz : ∀ j < 1, iteratedFDeriv ℝ j r x = 0 := by
    intro j hj
    have : j = 0 := by omega
    subst j
    ext v
    simp [r]
  have h := iteratedFDeriv_mul_eq_zero_of_orders hf hr hzero hz (k := m) (by omega)
  have he : (fun y => f y * r y) = (fun y => f y * g y) - (fun y => f y * g x) := by
    funext y
    exact mul_sub _ _ _
  have hm : (m : ℕ∞ω) ≤ ∞ := by simp
  rw [he, iteratedFDeriv_sub_apply ((hf.mul hg).of_le hm)
    ((hf.mul contDiffAt_const).of_le hm)] at h
  have hv := congrArg (fun (T : E [×m]→L[ℝ] ℂ) => T v) (sub_eq_zero.mp h)
  have hc : iteratedFDeriv ℝ m (fun y => f y * g x) x =
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (g x)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m f x) :=
    iteratedFDeriv_smul_const_apply (A := ℂ) (v := g x) (hf.of_le hm)
  rw [hc] at hv
  exact hv

private theorem iteratedFDeriv_diagonal_eq_zero {m : ℕ} (T : E [×m]→L[ℝ] ℂ)
    {k : ℕ} (hk : k < m) : iteratedFDeriv ℝ k (fun x => T (fun _ => x)) 0 = 0 := by
  let p : FormalMultilinearSeries ℝ E ℂ := fun j => if h : m = j then h ▸ T else 0
  have hseries : HasFiniteFPowerSeriesOnBall (fun x => T (fun _ => x)) p 0 (m + 1) 1 := by
    refine HasFiniteFPowerSeriesOnBall.mk' ?_ (by simp) ?_
    · intro j hj
      have hne : m ≠ j := by omega
      simp [p, hne]
    · intro y _
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
      · simp [p]
      · intro j _ hj
        simp [p, Ne.symm hj]
  ext v
  rw [hseries.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [p, Nat.ne_of_gt hk]

end ProductDerivatives

section Gram

variable {I : Type*} [Fintype I] {m : ℕ}

private theorem rootGram_permanent_pos (v : Fin m → I → ℝ) (x : I → ℝ)
    (hx : ∀ i, ∑ a, v i a * x a ≠ 0) :
    0 < ∑ σ : Equiv.Perm (Fin m), ∏ i, ∑ a, v i a * v (σ i) a := by
  classical
  let term (σ : Equiv.Perm (Fin m)) (a : Fin m → I) := ∏ i, v (σ i) (a i)
  let coeff (a : Fin m → I) := ∑ σ, term σ a
  have hweight (u : Fin m → I → ℝ) :
      (∑ a : Fin m → I, (∏ i, u i (a i)) * coeff a) =
        ∑ σ : Equiv.Perm (Fin m), ∏ i, ∑ j : I, u i j * v (σ i) j := by
    simp only [coeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [term, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : Fin m) (j : I) => u i j * v (σ i) j)).symm
  have hnonzero : ∃ a, coeff a ≠ 0 := by
    by_contra! h
    have he := hweight (fun _ => x)
    have he' : (∑ σ : Equiv.Perm (Fin m), ∏ i, ∑ j : I, x j * v (σ i) j) = 0 := by
      simpa only [h, mul_zero, Finset.sum_const_zero] using he.symm
    have hp (σ : Equiv.Perm (Fin m)) : (∏ i, ∑ j : I, x j * v (σ i) j) =
        ∏ i, ∑ j : I, x j * v i j := Equiv.prod_comp σ (fun i => ∑ j : I, x j * v i j)
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he'
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ => by simpa [mul_comm] using hx i)) he'
  have hterm (τ σ : Equiv.Perm (Fin m)) (a : Fin m → I) :
      term (τ * σ) (a ∘ σ) = term τ a :=
    Equiv.prod_comp σ (fun i => v (τ i) (a i))
  have hperm (σ : Equiv.Perm (Fin m)) (a : Fin m → I) : coeff (a ∘ σ) = coeff a := by
    change (∑ τ, term τ (a ∘ σ)) = _
    rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun τ => term τ (a ∘ σ))]
    exact Finset.sum_congr rfl fun τ _ => hterm τ σ a
  have hreindex (σ : Equiv.Perm (Fin m)) : (∑ a, term σ a * coeff a) =
      ∑ a, term 1 a * coeff a := by
    rw [← (Equiv.arrowCongr σ.symm (Equiv.refl I)).sum_comp (fun a => term σ a * coeff a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    change term σ (a ∘ σ) * coeff (a ∘ σ) = _
    rw [hperm, ← hterm 1 σ a, one_mul]
  have hsquares : (∑ a, coeff a ^ 2) = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
      (∑ a, term 1 a * coeff a) := by
    calc
      _ = ∑ a, ∑ τ : Equiv.Perm (Fin m), term τ a * coeff a := by
        simp only [← Finset.sum_mul, ← pow_two, coeff]
      _ = ∑ τ : Equiv.Perm (Fin m), ∑ a, term τ a * coeff a := Finset.sum_comm
      _ = _ := by simp [hreindex, nsmul_eq_mul]
  obtain ⟨a, ha⟩ := hnonzero
  have hpos : 0 < ∑ a, coeff a ^ 2 :=
    Finset.sum_pos' (fun a _ => sq_nonneg (coeff a)) ⟨a, Finset.mem_univ _, sq_pos_of_ne_zero ha⟩
  rw [hsquares] at hpos
  rw [← hweight v]
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

end Gram

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private abbrev RootIndex (ι : Type*) (n : ℕ) := ι × Fin n × Fin n

private def vandermondeFactor (r : RootIndex ι n) (θ : TorusAngles ι n) : ℂ :=
  if r.2.1 < r.2.2 then circlePoint (θ (r.1, r.2.1)) - circlePoint (θ (r.1, r.2.2)) else 1

omit [DecidableEq ι] in
private theorem vandermonde_eq_prod (θ : TorusAngles ι n) :
    vandermonde ι n θ = ∏ r : RootIndex ι n, vandermondeFactor r θ := by
  simp only [Fintype.prod_prod_type, vandermonde, vandermondeFactor]

/-- The diagonal circle parametrization is smooth. -/
theorem contDiff_circlePoint : ContDiff ℝ ∞ circlePoint := by
  unfold circlePoint
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

omit [DecidableEq ι] in
private theorem contDiff_vandermondeFactor (r : RootIndex ι n) :
    ContDiff ℝ ∞ (vandermondeFactor r) := by
  by_cases hr : r.2.1 < r.2.2
  · have he : vandermondeFactor r = fun θ =>
        circlePoint (θ (r.1, r.2.1)) - circlePoint (θ (r.1, r.2.2)) := by
      funext θ
      simp [vandermondeFactor, hr]
    rw [he]
    exact (contDiff_circlePoint.comp (contDiff_apply ℝ (fun _ : ι × Fin n => ℝ) (r.1, r.2.1))).sub
      (contDiff_circlePoint.comp (contDiff_apply ℝ (fun _ : ι × Fin n => ℝ) (r.1, r.2.2)))
  · have he : vandermondeFactor r = fun _ => 1 := by
      funext θ
      simp [vandermondeFactor, hr]
    rw [he]
    exact contDiff_const

/-- The unitary Vandermonde in angle coordinates is smooth. -/
theorem contDiff_unitaryVandermonde : ContDiff ℝ ∞ (vandermonde ι n) := by
  rw [show vandermonde ι n = fun θ => ∏ r : RootIndex ι n, vandermondeFactor r θ from
    funext vandermonde_eq_prod]
  exact contDiff_prod fun r _ => contDiff_vandermondeFactor r

omit [DecidableEq ι] in
/-- Nonvanishing of the Vandermonde is equivalent to distinct eigenvalues in each factor. -/
theorem unitaryVandermonde_ne_zero_iff (θ : TorusAngles ι n) :
    vandermonde ι n θ ≠ 0 ↔ ∀ i, Injective fun k => circlePoint (θ (i, k)) := by
  have h : vandermonde ι n θ ≠ 0 ↔
      ∀ (i : ι) (k l : Fin n), k < l → circlePoint (θ (i, k)) ≠ circlePoint (θ (i, l)) := by
    simp only [vandermonde, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    refine forall_congr' fun i => forall_congr' fun k => forall_congr' fun l => ?_
    by_cases hkl : k < l <;> simp [hkl, sub_ne_zero]
  rw [h]
  refine ⟨fun h i k l he => ?_, fun h i k l hk he => hk.ne (h i he)⟩
  rcases lt_trichotomy k l with hk | heq | hl
  · exact (h i k l hk he).elim
  · exact heq
  · exact (h i l k hl he.symm).elim

/-- The regular angle locus is open. -/
theorem isOpen_unitaryRegularAngles : IsOpen {θ | vandermonde ι n θ ≠ 0} :=
  isOpen_ne_fun contDiff_unitaryVandermonde.continuous continuous_const

private def rootForm (r : RootIndex ι n) : TorusAngles ι n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin n => ℝ) (r.1, r.2.1) -
    ContinuousLinearMap.proj (r.1, r.2.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem rootForm_apply (r : RootIndex ι n) (θ : TorusAngles ι n) :
    rootForm r θ = θ (r.1, r.2.1) - θ (r.1, r.2.2) := rfl

private theorem rootForm_eq_sum (r : RootIndex ι n) (θ : TorusAngles ι n) :
    rootForm r θ = ∑ a : ι × Fin n, rootDirection ι n r a * θ a := by
  classical
  simp only [rootForm_apply, rootDirection, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1 <;> simp [Pi.single_apply, Finset.sum_ite_eq']

private theorem cexp_factor_at_zero : ∃ C : ℂ → ℂ, ContDiffAt ℝ ∞ C 0 ∧ C 0 = 1 ∧
    ∀ z, Complex.exp z = 1 + z * C z := by
  obtain ⟨R, hR, hEq⟩ := (analyticAt_cexp (z := 0)).exists_eq_sum_add_pow_mul 2
  refine ⟨fun z => 1 + z * R z, ?_, by simp, fun z => ?_⟩
  · have hR' : ContDiffAt ℝ ∞ R 0 := hR.restrictScalars.contDiffAt
    exact contDiffAt_const.add (contDiffAt_id.mul hR')
  · rw [hEq z]
    simp [Finset.sum_range_succ, iteratedDeriv_one, Complex.deriv_exp, smul_eq_mul]
    ring

private theorem exists_collision_factorization (θ₀ : TorusAngles ι n) :
    ∃ (A : TorusAngles ι n → ℂ), ContDiffAt ℝ ∞ A 0 ∧ A 0 ≠ 0 ∧
      ∀ h, vandermonde ι n (θ₀ + h) =
        (∏ j : Fin (collisionRoots ι n θ₀).card,
          (rootForm ((collisionRoots ι n θ₀).equivFin.symm j) h : ℂ)) * A h := by
  classical
  obtain ⟨C, hC, hC₀, hCE⟩ := cexp_factor_at_zero
  let s := collisionRoots ι n θ₀
  let factor (r : RootIndex ι n) (h : TorusAngles ι n) :=
    circlePoint (θ₀ (r.1, r.2.1)) * circlePoint (h (r.1, r.2.2)) * Complex.I *
      C ((rootForm r h : ℂ) * Complex.I)
  let a (r : RootIndex ι n) (h : TorusAngles ι n) :=
    if r ∈ s then factor r h else vandermondeFactor r (θ₀ + h)
  have hf (r : RootIndex ι n) : ContDiffAt ℝ ∞ (factor r) 0 := by
    have hr : ContDiffAt ℝ ∞ (fun h => (rootForm r h : ℂ) * Complex.I) 0 := by
      exact (Complex.ofRealCLM.contDiff.comp (rootForm r).contDiff).contDiffAt.mul contDiffAt_const
    have hcomp : ContDiffAt ℝ ∞ (fun h => C ((rootForm r h : ℂ) * Complex.I)) 0 := by
      have ht : ContDiffAt ℝ ∞ C ((rootForm r 0 : ℂ) * Complex.I) := by simpa using hC
      exact ht.comp (0 : TorusAngles ι n) hr
    have hcirc := contDiff_circlePoint.comp
      (contDiff_apply ℝ (fun _ : ι × Fin n => ℝ) (r.1, r.2.2))
    exact ((contDiffAt_const.mul hcirc.contDiffAt).mul contDiffAt_const).mul hcomp
  have ha (r : RootIndex ι n) : ContDiffAt ℝ ∞ (a r) 0 := by
    by_cases hr : r ∈ s
    · have he : a r = factor r := funext fun h => by simp [a, hr]
      rw [he]
      exact hf r
    · have he : a r = fun h => vandermondeFactor r (θ₀ + h) :=
        funext fun h => by simp [a, hr]
      rw [he]
      exact ((contDiff_vandermondeFactor r).comp (contDiff_const.add contDiff_id)).contDiffAt
  have han (r : RootIndex ι n) : a r 0 ≠ 0 := by
    by_cases hr : r ∈ s
    · simp [a, hr, factor, hC₀, circlePoint]
    · simp only [a, ite_eq_right hr, add_zero, vandermondeFactor]
      split_ifs with hlt
      · have he : circlePoint (θ₀ (r.1, r.2.1)) ≠ circlePoint (θ₀ (r.1, r.2.2)) := by
          intro he
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he⟩)
        exact sub_ne_zero.mpr he
      · exact one_ne_zero
  refine ⟨fun h => ∏ r, a r h, contDiffAt_prod (fun r _ => ha r),
    Finset.prod_ne_zero_iff.mpr (fun r _ => han r), fun h => ?_⟩
  have hp : (∏ j : Fin s.card, (rootForm (s.equivFin.symm j).1 h : ℂ)) =
      ∏ r : RootIndex ι n, if r ∈ s then (rootForm r h : ℂ) else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc
      _ = ∏ r : s, (rootForm r.1 h : ℂ) :=
        Equiv.prod_comp s.equivFin.symm (fun r : s => (rootForm r.1 h : ℂ))
      _ = _ := Finset.prod_coe_sort (s := s) (f := fun r => (rootForm r h : ℂ))
  rw [vandermonde_eq_prod, hp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hr : r ∈ s
  · obtain ⟨hlt, he⟩ := (Finset.mem_filter.mp hr).2
    simp only [vandermondeFactor, ite_eq_left hlt, ite_eq_left hr, a, factor, Pi.add_apply,
      circlePoint_add, he]
    have hcircle : circlePoint (h (r.1, r.2.1)) =
        circlePoint (h (r.1, r.2.2)) * Complex.exp ((rootForm r h : ℂ) * Complex.I) := by
      rw [rootForm_apply]
      change circlePoint (h (r.1, r.2.1)) =
        circlePoint (h (r.1, r.2.2)) * circlePoint (h (r.1, r.2.1) - h (r.1, r.2.2))
      rw [← circlePoint_add]
      congr 1
      ring
    rw [hcircle, hCE ((rootForm r h : ℂ) * Complex.I)]
    ring
  · simp [a, hr]

/-- The product of the collision root forms, with one multilinear slot per root. -/
def unitaryCollisionPolynomial (θ₀ : TorusAngles ι n) :
    (TorusAngles ι n) [×(collisionRoots ι n θ₀).card]→L[ℝ] ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (collisionRoots ι n θ₀).card) ℂ)
    |>.compContinuousLinearMap fun j =>
      Complex.ofRealCLM.comp (rootForm ((collisionRoots ι n θ₀).equivFin.symm j))

omit [DecidableEq ι] in
private theorem collisionPolynomial_apply (θ₀ : TorusAngles ι n)
    (v : Fin (collisionRoots ι n θ₀).card → TorusAngles ι n) :
    unitaryCollisionPolynomial θ₀ v = ∏ j : Fin (collisionRoots ι n θ₀).card,
      (rootForm ((collisionRoots ι n θ₀).equivFin.symm j) (v j) : ℂ) := by
  simp [unitaryCollisionPolynomial, ContinuousMultilinearMap.mkPiAlgebra_apply]

/-- The derivatives of the Vandermonde below the number of collision roots vanish. -/
theorem iteratedFDeriv_unitaryVandermonde_eq_zero (θ₀ : TorusAngles ι n) {k : ℕ}
    (hk : k < (collisionRoots ι n θ₀).card) : iteratedFDeriv ℝ k (vandermonde ι n) θ₀ = 0 := by
  obtain ⟨A, hA, _, hV⟩ := exists_collision_factorization θ₀
  let P := unitaryCollisionPolynomial θ₀
  have hP : ContDiff ℝ ∞ (fun h => P (fun _ => h)) := P.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have he : (fun h => vandermonde ι n (θ₀ + h)) = fun h => P (fun _ => h) * A h := by
    funext h
    rw [collisionPolynomial_apply, hV]
  rw [← add_zero θ₀, ← iteratedFDeriv_comp_add_left, he]
  exact iteratedFDeriv_mul_eq_zero_of_orders hP.contDiffAt hA
    (fun _ hj => iteratedFDeriv_diagonal_eq_zero P hj) (b := 0) (by simp) (by simpa using hk)

/-- The top collision derivative is the only term contributed by the Vandermonde
in Leibniz's rule at a collision point. -/
theorem collisionDerivative_vandermonde_mul (θ₀ : TorusAngles ι n) {F : TorusAngles ι n → ℂ}
    (hF : ContDiffAt ℝ ∞ F θ₀) :
    collisionDerivative ι n θ₀ (fun θ => vandermonde ι n θ * F θ) θ₀ =
      collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * F θ₀ :=
  iteratedFDeriv_mul_of_lower_eq_zero contDiff_unitaryVandermonde.contDiffAt hF
    (fun _ hj => iteratedFDeriv_unitaryVandermonde_eq_zero θ₀ hj) _

/-- The collision derivative of the Vandermonde is nonzero at its base point. -/
theorem collisionDerivative_vandermonde_ne_zero (θ₀ : TorusAngles ι n) :
    collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ ≠ 0 := by
  obtain ⟨A, hA, hA₀, hV⟩ := exists_collision_factorization θ₀
  let P := unitaryCollisionPolynomial θ₀
  let s := collisionRoots ι n θ₀
  let v (i : Fin s.card) : TorusAngles ι n := rootDirection ι n (s.equivFin.symm i)
  have hP : ContDiff ℝ ∞ (fun h => P (fun _ => h)) := P.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have he : (fun h => vandermonde ι n (θ₀ + h)) = fun h => P (fun _ => h) * A h := by
    funext h
    rw [collisionPolynomial_apply, hV]
  change iteratedFDeriv ℝ s.card (vandermonde ι n) θ₀ v ≠ 0
  have hshift : iteratedFDeriv ℝ s.card (vandermonde ι n) θ₀ =
      iteratedFDeriv ℝ s.card (fun h => vandermonde ι n (θ₀ + h)) 0 := by
    rw [iteratedFDeriv_comp_add_left, add_zero]
  rw [hshift, he, iteratedFDeriv_mul_of_lower_eq_zero hP.contDiffAt hA
    (fun _ hj => iteratedFDeriv_diagonal_eq_zero P hj), ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  refine mul_ne_zero ?_ hA₀
  have hp : (∑ σ : Equiv.Perm (Fin s.card), P (fun i => v (σ i))) =
      ((∑ σ : Equiv.Perm (Fin s.card), ∏ i, ∑ a : ι × Fin n, v i a * v (σ i) a) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [collisionPolynomial_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
      congrArg Complex.ofReal (rootForm_eq_sum (s.equivFin.symm i).1 (v (σ i)))
  have hpos := rootGram_permanent_pos v (fun a => (a.2.val : ℝ)) (by
    intro j
    rw [← rootForm_eq_sum, rootForm_apply]
    have hlt : (s.equivFin.symm j).1.2.1 < (s.equivFin.symm j).1.2.2 :=
      ((Finset.mem_filter.mp (s.equivFin.symm j).2).2).1
    apply sub_ne_zero.mpr
    change ((s.equivFin.symm j).1.2.1.val : ℝ) ≠ ((s.equivFin.symm j).1.2.2.val : ℝ)
    exact_mod_cast (fun he => hlt.ne (Fin.ext he) :
      (s.equivFin.symm j).1.2.1.val ≠ (s.equivFin.symm j).1.2.2.val))
  rw [hp]
  exact_mod_cast hpos.ne'

/-- Regular angles are dense, since local vanishing would force the collision derivative
at the centre to vanish. -/
theorem dense_unitaryRegularAngles : Dense {θ | vandermonde ι n θ ≠ 0} := by
  intro θ₀
  rw [mem_closure_iff_frequently]
  by_contra h
  have he : vandermonde ι n =ᶠ[𝓝 θ₀] (fun _ => 0) := by
    filter_upwards [Filter.not_frequently.mp h] with θ hθ
    exact not_not.mp (show ¬ vandermonde ι n θ ≠ 0 from hθ)
  have hz := (he.iteratedFDeriv ℝ (collisionRoots ι n θ₀).card).eq_of_nhds
  apply collisionDerivative_vandermonde_ne_zero θ₀
  unfold collisionDerivative
  rw [hz]
  simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply]

end Torus

end Langlands.RealReductive
