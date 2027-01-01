import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus

/-! # Local conjugation into a closed subgroup with an invariant complement -/

noncomputable section
open Set Filter NormedSpace Langlands.LinearLieGroup
open scoped Topology
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A projection onto the exponential Lie algebra whose kernel is
invariant under conjugation by the subgroup. -/
structure LieProjection (H : Subgroup Aˣ) (L : Submodule ℝ A) where
  proj : A →L[ℝ] A
  mem : ∀ x, proj x ∈ L
  fix : ∀ x ∈ L, proj x = x
  invariant : ∀ a ∈ H, ∀ v, proj v = 0 → proj (a.val * v * (a⁻¹).val) = 0

namespace LieProjection
variable {H : Subgroup Aˣ} {L : Submodule ℝ A} (P : LieProjection H L)

/-- Coordinates with the subgroup factor first. -/
def coords (z : A) := exp (P.proj z) * exp (z - P.proj z)

theorem inj_coords : ∃ U ∈ 𝓝 (0 : A), InjOn P.coords U := by
  have h : HasStrictFDerivAt exp (1 : A →L[ℝ] A) (0 : A) := hasStrictFDerivAt_exp_zero
  have h₁ : HasStrictFDerivAt (fun z => exp (P.proj z)) ((1 : A →L[ℝ] A).comp P.proj) 0 :=
    HasStrictFDerivAt.comp _ (by rw [map_zero]; exact h) P.proj.hasStrictFDerivAt
  have h₂ : HasStrictFDerivAt (fun z => exp (z - P.proj z))
      ((1 : A →L[ℝ] A).comp (ContinuousLinearMap.id ℝ A - P.proj)) 0 :=
    HasStrictFDerivAt.comp _ (f := fun z => z - P.proj z) (by rw [map_zero, sub_zero]; exact h)
      (ContinuousLinearMap.id ℝ A - P.proj).hasStrictFDerivAt
  have hd : HasStrictFDerivAt P.coords (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := by
    refine (h₁.mul' h₂).congr_fderiv ?_
    ext z
    simp [exp_zero]
  let e := hd.toOpenPartialHomeomorph _
  exact ⟨e.source, e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source, e.injOn⟩

variable (hL : IsExpLieAlgebra H L)

include hL in
theorem transverse (a : Aˣ) (ha : a ∈ H) :
    ∀ᶠ v in 𝓝 (0 : A), P.proj v = 0 →
      expUnit A v * a * (expUnit A v)⁻¹ ∈ H →
      expUnit A v * a * (expUnit A v)⁻¹ = a := by
  let w := fun v : A => a.val * v * (a⁻¹).val
  let c := fun v : A => expUnit A v * (expUnit A (w v))⁻¹
  let e := expPartialHomeomorph A
  let y := fun v : A => e.symm (c v).val
  have hw : Tendsto w (𝓝 0) (𝓝 0) := by
    have h : Continuous w := (continuous_const.mul continuous_id).mul continuous_const
    simpa [w] using (h.tendsto 0)
  have hc : Tendsto (fun v => (c v).val) (𝓝 0) (𝓝 1) := by
    have h : Continuous c := (continuous_expUnit A).mul
      ((continuous_expUnit A).comp ((continuous_const.mul continuous_id).mul continuous_const)).inv
    simpa [Function.comp_def, c, w, exp_zero] using (Units.continuous_val.comp h).tendsto 0
  have he : (1 : A) ∈ e.target := one_mem_expPartialHomeomorph_target A
  have hy : Tendsto y (𝓝 0) (𝓝 0) := by
    have h := (e.continuousAt_symm he).tendsto.comp hc
    rw [show e.symm 1 = 0 from expPartialHomeomorph_symm_one A] at h
    exact h
  obtain ⟨U, hU, inj⟩ := P.inj_coords
  obtain ⟨V, hV, h0, -, hmem⟩ := hL.exists_nhds
  have hyw : Tendsto (fun v => y v + w v) (𝓝 0) (𝓝 0) := by simpa using hy.add hw
  filter_upwards [hU, hyw hU, hy (hV.mem_nhds h0), hc (e.open_target.mem_nhds he)]
    with v hv hv' hyv hcv
  intro hv0 hx
  have hc' : c v = expUnit A v * a * (expUnit A v)⁻¹ * a⁻¹ := by
    unfold c w
    rw [expUnit_conj]
    group
  have hexp : expUnit A (y v) = c v := Units.ext (e.right_inv hcv)
  have hyL : y v ∈ L := hmem _ hyv (by rw [hexp, hc']; exact H.mul_mem hx (H.inv_mem ha))
  have hp : P.proj (y v + w v) = y v := by
    rw [map_add, P.fix _ hyL, P.invariant _ ha _ hv0, add_zero]
  have hprod : expUnit A (y v) * expUnit A (w v) = expUnit A v := by
    rw [hexp]
    exact inv_mul_cancel_right _ _
  have heq : y v + w v = v := by
    apply inj hv' hv
    rw [coords, coords, hp, hv0, add_sub_cancel_left, sub_zero, exp_zero, one_mul]
    exact congrArg Units.val hprod
  have hy0 : y v = 0 := hp.symm.trans ((congrArg P.proj heq).trans hv0)
  have hc1 : c v = 1 := by rw [← hexp, hy0]; exact Units.ext (exp_zero)
  exact mul_inv_eq_one.mp (hc'.symm.trans hc1)

include P hL in
theorem local_conj (a : Aˣ) (ha : a ∈ H) :
    ∀ᶠ u in 𝓝 (1 : Aˣ), u * a * u⁻¹ ∈ H → ∃ v ∈ H, v * a * v⁻¹ = u * a * u⁻¹ := by
  have aux : ∀ᶠ x in 𝓝 (1 : A), ∀ u : Aˣ, u.val = x →
      u * a * u⁻¹ ∈ H → ∃ v ∈ H, v * a * v⁻¹ = u * a * u⁻¹ := by
    rw [← ClosedSubgroup.map_exp_mul_exp P.proj, eventually_map]
    have ht : Tendsto (fun z => z - P.proj z) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun z => z - P.proj z) := continuous_id.sub P.proj.continuous
      simpa using h.tendsto 0
    filter_upwards [ht.eventually (P.transverse hL a ha)] with z hz
    intro u hu hmem
    let g := expUnit A (P.proj z)
    let v := expUnit A (z - P.proj z)
    have hg : g ∈ H := hL.expUnit_mem _ (P.mem z)
    have he : u = g * v := Units.ext hu
    have hvg : v * a * v⁻¹ = g⁻¹ * (u * a * u⁻¹) * g := by rw [he]; group
    have hv : v * a * v⁻¹ = a :=
      hz (by rw [map_sub, P.fix _ (P.mem z), sub_self]) (by
        rw [hvg]
        exact H.mul_mem (H.mul_mem (H.inv_mem hg) hmem) hg)
    refine ⟨g, hg, ?_⟩
    rw [he, mul_inv_rev, mul_assoc g v a, mul_assoc g (v * a), ← mul_assoc (v * a), hv,
      ← mul_assoc]
  filter_upwards [(Units.continuous_val.tendsto (1 : Aˣ)).eventually aux] with u hu
  exact hu u rfl

end LieProjection
end Langlands.Endoscopy.GeometricTransfer
