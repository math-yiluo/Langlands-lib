import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Intertwiners across a subgroup of index at most two -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 450000

open scoped InnerProductSpace

namespace Langlands.Archimedean

variable {G E F : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (R : G →* (E →L[ℂ] E)) (S : G →* (F →L[ℂ] F))

omit [CompleteSpace E] [CompleteSpace F] in
private theorem action_mul_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : G →* (V →L[ℂ] V)) (g h : G) (v : V) : P (g * h) v = P g (P h v) := by
  rw [map_mul, mul_apply_eq_comp]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem action_inv_cancel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : G →* (V →L[ℂ] V)) (g : G) (v : V) : P g (P g⁻¹ v) = v := by
  rw [← action_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]

/-- A nonzero bounded intertwiner between irreducible unitary representations is a
continuous linear equivalence. -/
theorem exists_equivalence_of_nonzero_unitary_intertwiner
    (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hS : ∀ g x y, ⟪S g x, S g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirrR : IsTopologicallyIrreducible R) (hirrS : IsTopologicallyIrreducible S)
    (T : E →L[ℂ] F) (hn : T ≠ 0) (hT : ∀ g x, T (R g x) = S g (T x)) :
    ∃ e : E ≃L[ℂ] F, ∀ g x, e (R g x) = S g (e x) := by
  have hadj (g : G) (y : F) : T.adjoint (S g y) = R g (T.adjoint y) := by
    apply ext_inner_right ℂ
    intro x
    calc
      _ = ⟪S g y, S g (T (R g⁻¹ x))⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left, ← hT, action_inv_cancel]
      _ = ⟪y, T (R g⁻¹ x)⟫_ℂ := hS _ _ _
      _ = _ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← hR g (T.adjoint y), action_inv_cancel]
  have hcomm (g : G) : Commute (T.adjoint.comp T) (R g) := by
    apply ContinuousLinearMap.ext
    intro x
    change T.adjoint (T (R g x)) = R g (T.adjoint (T x))
    rw [hT, hadj]
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute R hR hirrR _ hcomm
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    exact hn (ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp hc)
  let L : F →L[ℂ] E := c⁻¹ • T.adjoint
  have hl : Function.LeftInverse L T := by
    intro x
    have hx : T.adjoint (T x) = c • x := congrArg (fun U : E →L[ℂ] E => U x) hc
    change c⁻¹ • T.adjoint (T x) = x
    rw [hx, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hstable (g : G) : ∀ y ∈ T.range, S g y ∈ T.range := by
    rintro y ⟨x, rfl⟩
    exact ⟨R g x, hT g x⟩
  rcases hirrS.2 T.range (hl.isClosed_range L.continuous T.continuous) hstable with h | h
  · exact (hn (ContinuousLinearMap.ext fun x =>
      LinearMap.congr_fun (LinearMap.range_eq_bot.mp h) x)).elim
  · exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hl.injective) h, hT⟩

omit [CompleteSpace E] [CompleteSpace F] in
private def twistedAction (δ : G →* ℂ) : G →* (F →L[ℂ] F) where
  toFun g := δ g • S g
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [map_mul, smul_apply, mul_apply_eq_comp, map_smul, smul_smul]
    rw [mul_comm (δ g)]

/-- A nonzero intertwiner on the kernel of a quadratic character produces an equivalence
of irreducible unitary representations, possibly after twisting by that character. -/
theorem unitary_equivalent_or_quadratic_twist
    (hR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hS : ∀ g x y, ⟪S g x, S g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirrR : IsTopologicallyIrreducible R) (hirrS : IsTopologicallyIrreducible S)
    (δ : G →* ℂ) (hδ : ∀ g, δ g = 1 ∨ δ g = -1)
    (A : E →L[ℂ] F) (hn : A ≠ 0) (hA : ∀ g, δ g = 1 → ∀ x, A (R g x) = S g (A x)) :
    (∃ e : E ≃L[ℂ] F, ∀ g x, e (R g x) = S g (e x)) ∨
      ∃ e : E ≃L[ℂ] F, ∀ g x, e (R g x) = δ g • S g (e x) := by
  classical
  by_cases h : ∃ r, δ r = -1
  swap
  · left
    exact exists_equivalence_of_nonzero_unitary_intertwiner R S hR hS hirrR hirrS A hn fun g =>
      hA g ((hδ g).resolve_right (fun hg => h ⟨g, hg⟩))
  obtain ⟨r, hr⟩ := h
  let C (g : G) (T : E →L[ℂ] F) := (S g⁻¹).comp (T.comp (R g))
  have hc (g h : G) (T : E →L[ℂ] F) : C (g * h) T = C h (C g T) := by
    apply ContinuousLinearMap.ext
    intro x
    change S ((g * h)⁻¹) (T (R (g * h) x)) = S h⁻¹ (S g⁻¹ (T (R g (R h x))))
    rw [mul_inv_rev, action_mul_apply, action_mul_apply]
  have hp (g : G) (hg : δ g = 1) : C g A = A := by
    apply ContinuousLinearMap.ext
    intro x
    change S g⁻¹ (A (R g x)) = A x
    rw [hA g hg, ← action_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self]
  have hrinv : δ r⁻¹ = -1 := by
    have h := δ.map_mul r r⁻¹
    rw [mul_inv_cancel, map_one, hr, neg_one_mul] at h
    apply neg_injective
    simpa only [neg_neg] using h.symm
  have hm (g : G) (hg : δ g = -1) : C g A = C r A := by
    have hker : δ (g * r⁻¹) = 1 := by rw [map_mul, hg, hrinv]; norm_num
    calc
      C g A = C ((g * r⁻¹) * r) A := by rw [inv_mul_cancel_right]
      _ = C r A := by rw [hc, hp _ hker]
  have hsum (g : G) : C g (A + C r A) = A + C r A := by
    have hlin : C g (A + C r A) = C g A + C (r * g) A := by
      rw [hc]
      apply ContinuousLinearMap.ext
      intro x
      change S g⁻¹ (A (R g x) + (C r A) (R g x)) = _
      rw [map_add]
      rfl
    rw [hlin]
    rcases hδ g with hg | hg
    · rw [hp g hg, hm (r * g) (by rw [map_mul, hr, hg, mul_one])]
    · rw [hm g hg, hp (r * g) (by rw [map_mul, hr, hg]; norm_num), add_comm]
  have hdiff (g : G) : C g (A - C r A) = δ g • (A - C r A) := by
    have hlin : C g (A - C r A) = C g A - C (r * g) A := by
      rw [hc]
      apply ContinuousLinearMap.ext
      intro x
      change S g⁻¹ (A (R g x) - (C r A) (R g x)) = _
      rw [map_sub]
      rfl
    rcases hδ g with hg | hg
    · rw [hlin, hp g hg, hm (r * g) (by rw [map_mul, hr, hg, mul_one]), hg, one_smul]
    · rw [hlin, hm g hg, hp (r * g) (by rw [map_mul, hr, hg]; norm_num), hg,
        neg_one_smul, neg_sub]
  have hcov (T : E →L[ℂ] F) (g : G) (c : ℂ) (he : C g T = c • T) (x : E) :
      T (R g x) = c • S g (T x) := by
    have h := congrArg (fun U : E →L[ℂ] F => S g (U x)) he
    change S g (S g⁻¹ (T (R g x))) = S g (c • T x) at h
    rwa [action_inv_cancel, map_smul] at h
  by_cases hs : A + C r A = 0
  · right
    have hd : A - C r A ≠ 0 := by
      intro hd
      have hzero : (2 : ℂ) • A = 0 := by
        rw [two_smul]
        exact (congrArg (A + ·) (sub_eq_zero.mp hd)).trans hs
      exact hn ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
    let S' := twistedAction S δ
    have hS' (g : G) (x y : F) : ⟪S' g x, S' g y⟫_ℂ = ⟪x, y⟫_ℂ := by
      change ⟪δ g • S g x, δ g • S g y⟫_ℂ = _
      rcases hδ g with hg | hg
      · simpa only [hg, one_smul] using hS g x y
      · simpa only [hg, neg_one_smul, inner_neg_left, inner_neg_right, neg_neg] using hS g x y
    have hirrS' : IsTopologicallyIrreducible S' := by
      refine ⟨hirrS.1, fun W hW hst => hirrS.2 W hW fun g x hx => ?_⟩
      have h := hst g x hx
      change δ g • S g x ∈ W at h
      rcases hδ g with hg | hg
      · simpa only [hg, one_smul] using h
      · rw [hg, neg_one_smul, Submodule.neg_mem_iff] at h
        exact h
    exact exists_equivalence_of_nonzero_unitary_intertwiner R S' hR hS' hirrR hirrS'
      _ hd (fun g => hcov _ g _ (hdiff g))
  · left
    exact exists_equivalence_of_nonzero_unitary_intertwiner R S hR hS hirrR hirrS _ hs
      (fun g x => by simpa only [one_smul] using hcov _ g 1 (by rw [hsum, one_smul]) x)

end Langlands.Archimedean
