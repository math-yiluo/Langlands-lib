import Langlands.Stabilization.Ordinary.Local.OrbitalTranslateBound

/-! # Finite domination on compact support modulo the center -/

noncomputable section
open scoped CategoryTheory.MonObj
open Filter Topology MeasureTheory Langlands.Global Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.QuotientIntegration

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {v : Place F} {H : LocalTestData v}

private theorem finite_majorant (m : H.Measures)
    (hcont : ∀ i (f : H.Test), Continuous (fun x => H.eval i x f))
    (hne : ∀ i (x : (H.C i).points), ∃ f : H.Test, H.eval i x f ≠ 0)
    (i : H.I) (f : H.Test) : ∃ S : Finset H.Test,
      ∀ᶠ z in 𝓝 (1 : (H.C i).points), ∀ x,
        ‖H.eval i (z * x) f‖ ≤ ∑ g ∈ S, ‖H.eval i x g‖ := by
  classical
  let _ := m.topological i
  obtain ⟨K, hK, hs⟩ := (f i).property.2.2
  let U (g : H.Test) := {x | ‖H.eval i x f‖ < ‖H.eval i x g‖}
  have cover : K ⊆ ⋃ g, U g := by
    intro x _
    obtain ⟨g, hg⟩ := hne i x
    let c := ‖H.eval i x f‖ + 1
    have hpos : 0 < c := by unfold c; positivity
    refine Set.mem_iUnion.mpr ⟨((c : ℂ) / H.eval i x g) • g, ?_⟩
    change ‖H.eval i x f‖ < ‖H.eval i x _‖
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact lt_add_one _
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U
    (fun g => isOpen_lt (hcont i f).norm (hcont i g).norm) cover
  let B (x : (H.C i).points) := ∑ g ∈ S, ‖H.eval i x g‖
  have hB : Continuous B := continuous_finsetSum _ fun g _ => (hcont i g).norm
  have hk : ∀ᶠ z in 𝓝 (1 : (H.C i).points), ∀ y ∈ K, ‖H.eval i y f‖ < B (z⁻¹ * y) := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨g, hg, hl⟩ := Set.mem_iUnion₂.mp (hS hy)
    have hlt : ‖H.eval i y f‖ < B y := lt_of_lt_of_le hl
      (Finset.single_le_sum (f := fun g => ‖H.eval i y g‖) (fun _ _ => norm_nonneg _) hg)
    have ho : IsOpen {p : (H.C i).points × (H.C i).points |
        ‖H.eval i p.2 f‖ < B (p.1⁻¹ * p.2)} :=
      isOpen_lt ((hcont i f).comp continuous_snd).norm
        (hB.comp (continuous_fst.inv.mul continuous_snd))
    exact ho.mem_nhds (by simpa using hlt)
  refine ⟨S, ?_⟩
  filter_upwards [hk] with z hz x
  by_cases h : H.eval i (z * x) f = 0
  · rw [h, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨a, ha⟩ := hs _ h
  have e : z⁻¹ * (H.embed i a * (z * x)) = H.embed i a * x := by
    rw [← mul_assoc, ← (H.central i a _).eq, mul_assoc, inv_mul_cancel_left]
  have hlt := hz _ ha
  rw [e, H.eval_central, norm_mul] at hlt
  unfold B at hlt
  simp only [H.eval_central, norm_mul, ← Finset.mul_sum] at hlt
  exact (lt_of_mul_lt_mul_left hlt (norm_nonneg _)).le

theorem orbitalTranslateBound : OrbitalTranslateBoundStatement := by
  intro F _ _ v H m hcont hne
  refine ⟨finite_majorant m hcont hne, ?_⟩
  intro hc i a f
  let _ := m.topological i
  let _ := m.countable i
  obtain ⟨S, hS⟩ := finite_majorant m hcont hne i f
  let B (q : LeftQuotient (H.stabilizer i a)) := ∑ g ∈ S, ‖H.restrictOrbit i a g q‖
  have hi : Integrable B (m.quotient i a) :=
    integrable_finsetSum _ fun g _ => (hc i a g).norm
  let P (z : (H.C i).points) :=
    (H.ordinary i).orbitFunction a.val (fun y => H.eval i (z * y) f)
  apply continuousAt_of_dominated (F := P) _ _ hi
  · exact Eventually.of_forall fun q => by
      induction q using Quotient.inductionOn with
      | h x => exact ((hcont i f).comp
          (continuous_id.mul (continuous_const (y := x⁻¹ * a.val * x)))).continuousAt
  · apply Eventually.of_forall
    intro z
    have hP : Continuous (P z) := by
      apply (leftQuotient_isOpenQuotientMap (H.stabilizer i a)).isQuotientMap.continuous_iff.mpr
      exact (hcont i f).comp (continuous_const.mul
        ((continuous_inv.mul (continuous_const (y := a.val))).mul continuous_id))
    exact hP.aestronglyMeasurable
  · filter_upwards [hS] with z hz
    exact Eventually.of_forall fun q => by
      induction q using Quotient.inductionOn with
      | h x => exact hz (x⁻¹ * a.val * x)

end Langlands.Stabilization.Ordinary.Local
