import Langlands.Endoscopy.Generic.PacketPeriod

/-! # Extracting a continuous Whittaker functional from cutoff periods -/

namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean Langlands.RealReductive MeasureTheory Filter
open scoped Manifold ContDiff Topology

universe g j i h m

private theorem bounded_ultralimit (l : Ultrafilter ℕ) (z : ℕ → ℂ) (B : ℝ)
    (hz : ∀ᶠ n in (l : Filter ℕ), ‖z n‖ ≤ B) :
    ∃ w, ‖w‖ ≤ B ∧ Tendsto z (l : Filter ℕ) (𝓝 w) := by
  have hm : Metric.closedBall (0 : ℂ) B ∈ l.map z := by
    change ∀ᶠ n in (l : Filter ℕ), z n ∈ Metric.closedBall (0 : ℂ) B
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨w, hw, ht⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds' _ hm
  exact ⟨w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw, ht⟩

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : Subgroup G} [MeasurableSpace U] [BorelSpace U] (χ : U →* ℂˣ) (μ : Measure U)
    (R : HilbertRepresentation.{g,j} G) (L : R.Space →L[ℂ] ℂ)

private theorem shift [μ.IsMulRightInvariant] (c : U → ℂ) (u : U) (v : R.Space) :
    cutoffPeriod U χ μ R L c (R.action (u : G) v) =
    (χ u : ℂ) * cutoffPeriod U χ μ R L (fun x => c (x * u⁻¹)) v := by
  unfold cutoffPeriod
  rw [← integral_const_mul, ← integral_mul_right_eq_self (μ := μ)
    (fun x => (χ u : ℂ) * (c (x * u⁻¹) * ((χ x)⁻¹ : ℂˣ).val * L (R.action x.val v))) u]
  apply integral_congr_ae
  filter_upwards with x
  simp only [mul_inv_cancel_right, map_mul, mul_inv_rev, Units.val_mul, Subgroup.coe_mul,
    mul_apply_eq_comp]
  rw [← mul_assoc, mul_left_comm (χ u).val, ← mul_assoc (χ u).val, Units.mul_inv, one_mul]

omit [IsTopologicalGroup G] in
/-- A continuous compactly supported cutoff makes the integrand in `cutoffPeriod`
integrable for every Hilbert vector. -/
theorem integrable_cutoffPeriod_integrand [μ.IsHaarMeasure] (hχ : Continuous χ)
    {c : U → ℂ} (hc : Continuous c ∧ HasCompactSupport c) (v : R.Space) :
    Integrable (fun x => c x * ((χ x)⁻¹ : ℂˣ).val * L (R.action x.val v)) μ := by
  have hr : Continuous (fun x : U => R.action x.val v) :=
    R.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hc.1.mul (Units.continuous_coe_inv.comp hχ)).mul (L.continuous.comp hr)
  · apply hasCompactSupport_iff_eventuallyEq.mpr
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hc.2] with x hx
    simp [hx]
end

set_option maxHeartbeats 600000 in
/-- A nonvanishing packet sum yields a generic member, with no convergence
assumption on the individual sequences of coefficients. -/
theorem packetPeriod : PacketPeriodStatement.{g,j,i,h,m} := by
  intro F _ _ _ 𝔤 _ _ M _ I G _ _ _ _ w _ _ μ _ _ J _ R L c A hc hbound hshift hn
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨v, hv⟩ := hn
  by_contra hnone
  apply hv
  rw [tendsto_iff_ultrafilter]
  intro l hl
  have hz (a : J) : Tendsto (fun n => A a (c n) (v a)) (l : Filter ℕ) (𝓝 0) := by
    obtain ⟨S, C, hC⟩ := hbound a
    choose z hB ht using fun x : smoothVectors I (R a).action =>
      bounded_ultralimit l (fun n => A a (c n) x) _ ((hC x).filter_mono hl)
    let ℓ : smoothVectors I (R a).action →ₗ[ℂ] ℂ := {
      toFun := z
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (ht (x + y))
        apply ((ht x).add (ht y)).congr'
        filter_upwards with n
        change cutoffPeriod w.U w.χ μ (R a) (L a) (c n) x.val +
          cutoffPeriod w.U w.χ μ (R a) (L a) (c n) y.val =
          cutoffPeriod w.U w.χ μ (R a) (L a) (c n) (x.val + y.val)
        unfold cutoffPeriod
        rw [← integral_add (integrable_cutoffPeriod_integrand w.χ μ (R a) (L a) w.continuous (hc n) x.val)
          (integrable_cutoffPeriod_integrand w.χ μ (R a) (L a) w.continuous (hc n) y.val)]
        simp [map_add, mul_add]
      map_smul' := by
        intro t x
        change z (t • x) = t * z x
        apply tendsto_nhds_unique (ht (t • x))
        apply ((ht x).const_mul t).congr'
        filter_upwards with n
        change t * cutoffPeriod w.U w.χ μ (R a) (L a) (c n) x.val =
          cutoffPeriod w.U w.χ μ (R a) (L a) (c n) (t • x.val)
        unfold cutoffPeriod
        rw [← integral_const_mul]
        simp [map_smul, mul_left_comm t] }
    have he : IsWhittakerFunctional I (R a).action w.U w.χ ℓ := by
      refine ⟨⟨S,C,hB⟩, ?_⟩
      intro u x
      have h := ((hshift a u x).mono_left hl).add (ht x)
      simp only [sub_add_cancel, zero_add] at h
      apply tendsto_nhds_unique (ht (smoothRepresentation I (R a).action u.val x))
      apply (h.const_mul (w.χ u : ℂ)).congr'
      filter_upwards with n
      exact (shift w.χ μ (R a) (L a) (c n) u x.val).symm
    have heq : ℓ = 0 := by
      by_contra hne
      exact hnone ⟨a, ℓ, hne, he⟩
    have h0 : z (v a) = 0 := DFunLike.congr_fun heq (v a)
    rw [← h0]
    exact ht (v a)
  simpa using tendsto_finsetSum (a := fun _ : J => (0 : ℂ)) Finset.univ (fun a _ => hz a)

end Langlands.Endoscopy.Generic
