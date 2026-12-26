import Langlands.Stabilization.Local.EllipticFiniteness

/-! # Ellipticity and the norm of the second term -/

noncomputable section

namespace Langlands.Stabilization.Local.EllipticFiniteness

open Endoscopy Endoscopy.Nonstandard DualTwist TwistedTerms Multiplicative

variable (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)
  {Γ : Type*} [Group Γ] [Fintype Γ] (σ : Γ →* D.datum.Aut)
  (hσ : ∀ g, Commute (σ g) θ.val)

private def traceRoot (i : D.I) (j : ℕ) (g : Γ) : D.Y :=
  (θ.val ^ j * σ g).coweightEquiv (D.datum.coroot i)

include hσ in
private theorem trace_zero (hell : Elliptic D θ σ) {m : ℕ} (hm : θ.val ^ m = 1) (i : D.I) :
    ∑ j ∈ Finset.range m, ∑ g, traceRoot D θ σ i j g = 0 := by
  let f (j : ℕ) := ∑ g, traceRoot D θ σ i j g
  apply hell
  · refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun g _ => ?_
    rw [traceRoot, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply]
    exact Submodule.subset_span (Set.mem_range_self _)
  · intro k
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
    change (θ.val ^ j * σ g * σ k).coweightEquiv (D.datum.coroot i) =
      (θ.val ^ j * σ (g * k)).coweightEquiv (D.datum.coroot i)
    rw [map_mul, mul_assoc]
  · have step (j : ℕ) : θ.val.coweightEquiv (f j) = f (j + 1) := by
      unfold f
      rw [map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      change (θ.val ^ j * σ g * θ.val).coweightEquiv (D.datum.coroot i) =
        (θ.val ^ (j + 1) * σ g).coweightEquiv (D.datum.coroot i)
      rw [mul_assoc, (hσ g).eq, ← mul_assoc, pow_succ]
    have endpt : f m = f 0 := by simp only [f, traceRoot, hm, pow_zero]
    change θ.val.coweightEquiv (∑ j ∈ Finset.range m, f j) = _
    rw [map_sum]
    simp_rw [step]
    apply add_right_cancel (b := f 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, endpt]

include hσ in
private theorem norm_central (hell : Elliptic D θ σ) {m : ℕ} (hm : θ.val ^ m = 1)
    (t : DualTorus D) :
    (∏ j ∈ Finset.range m, dualAction D (θ.val ^ j) (∏ g, dualAction D (σ g) t)) ∈
      dualCentre D := by
  intro i
  have he := congrArg (fun y => t (ofAdd y)) (trace_zero D θ σ hσ hell hm i)
  simp only [ofAdd_sum, map_prod, ofAdd_zero, map_one] at he
  let e : DualTorus D →* ℂˣ :=
    { toFun := fun u => u (ofAdd (D.datum.coroot i)), map_one' := rfl, map_mul' := fun _ _ => rfl }
  change e _ = 1
  simp only [map_prod]
  exact he

omit [Fintype Γ] in
include hσ in
private theorem telescope (s : DualTorus D) (hs : ∀ g, dualAction D (σ g) s = s) (j : ℕ) :
    ∃ u : DualTorus D, (∀ g, dualAction D (σ g) u = u) ∧
      difference D θ u = s * (dualAction D (θ.val ^ j) s)⁻¹ := by
  induction j with
  | zero =>
    refine ⟨1, fun _ => map_one _, ?_⟩
    rw [map_one, pow_zero, map_one, MulAut.one_apply]
    exact (mul_inv_cancel s).symm
  | succ j ih =>
    obtain ⟨u, hu, hd⟩ := ih
    refine ⟨u * dualAction D (θ.val ^ j) s, fun g => ?_, ?_⟩
    · rw [map_mul, hu]
      have e := DFunLike.congr_fun (((hσ g).pow_right j).map (dualAction D)).eq s
      change dualAction D (σ g) (dualAction D (θ.val ^ j) s) =
        dualAction D (θ.val ^ j) (dualAction D (σ g) s) at e
      rw [e, hs]
    · rw [map_mul, hd, pow_succ', map_mul]
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, difference,
        MonoidHom.id_apply, MulEquiv.coe_toMonoidHom, div_eq_mul_inv, MulAut.mul_apply]
      rw [← mul_assoc, inv_mul_cancel_right]

/-- A fixed lift of the `m`-th power of the Galois norm, where `m` is a period
of the twist. -/
theorem norm_lift (hσ : ∀ g, Commute (σ g) θ.val)
    (hell : Elliptic D θ σ) {m : ℕ} (hm : θ.val ^ m = 1) (b : Second D) :
    ∃ c : First D θ, (∀ g, (terms D θ σ hσ).first g c = c) ∧
      (terms D θ σ hσ).d c = (∏ g, (terms D θ σ hσ).second g b) ^ m := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (dualCentre D) b
  let s := ∏ g, dualAction D (σ g) t
  have hs (k : Γ) : dualAction D (σ k) s = s := by
    unfold s
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft k) _ _ fun g => ?_
    change _ = dualAction D (σ (k * g)) t
    rw [map_mul, map_mul]
    rfl
  choose u hu hd using telescope D θ σ hσ s hs
  let p := QuotientGroup.mk' (dualCentre D)
  have hz : p (∏ j ∈ Finset.range m, dualAction D (θ.val ^ j) s) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (norm_central D θ σ hσ hell hm t)
  refine ⟨project D θ (∏ j ∈ Finset.range m, u j), fun g => ?_, ?_⟩
  · change project D θ (dualAction D (σ g) _) = _
    rw [map_prod (dualAction D (σ g))]
    simp_rw [hu]
  · change p (difference D θ (∏ j ∈ Finset.range m, u j)) =
      (∏ g, p (dualAction D (σ g) t)) ^ m
    have he (j : ℕ) : difference D θ (u j) * dualAction D (θ.val ^ j) s = s := by
      rw [hd]
      exact inv_mul_cancel_right s (dualAction D (θ.val ^ j) s)
    have e := Finset.prod_congr (s₁ := Finset.range m) rfl (fun j _ => he j)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at e
    have e' := congrArg p e
    rw [map_mul, hz, mul_one, map_pow] at e'
    rw [map_prod (difference D θ), e', ← map_prod]

end Langlands.Stabilization.Local.EllipticFiniteness
