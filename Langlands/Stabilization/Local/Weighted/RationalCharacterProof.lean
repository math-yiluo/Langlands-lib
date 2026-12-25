import Langlands.Stabilization.Local.Weighted.RationalCharacterStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SmallExponentialSubalgebra
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialConjugacy

/-! # Exponential and valuation calculations for the rational character germs -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.LocalGalois
open NormedSpace
universe u

namespace Langlands.Stabilization.Local.Weighted

section Exp
variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem exp_ball_mem :
    Metric.eball (0 : K) (expSeries K K).radius ∈ 𝓝 (0 : K) :=
  Metric.eball_mem_nhds _ (exponentialPositiveRadius K K)

private theorem exp_sum_near {X I : Type*} {l : Filter X} (s : Finset I)
    (f : I → X → K) (hf : ∀ i, Tendsto (f i) l (𝓝 0)) :
    ∀ᶠ t in l, exp (∑ i ∈ s, f i t) = ∏ i ∈ s, exp (f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : Tendsto (fun t => ∑ j ∈ s, f j t) l (𝓝 0) := by
      simpa using tendsto_finsetSum s (fun j _ => hf j)
    filter_upwards [(hf i).eventually exp_ball_mem, hs.eventually exp_ball_mem, ih]
      with t ht ht' he
    rw [Finset.sum_insert hi, Finset.prod_insert hi, exp_add_of_mem_ball ht ht', he]

private theorem exp_int_near (m : ℤ) :
    ∀ᶠ x : K in 𝓝 0, exp ((m : K) * x) = exp x ^ m := by
  filter_upwards [exp_ball_mem (K := K)] with x hx
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa [nsmul_eq_mul] using exp_nat_smul_of_mem_eball hx n
  · have hneg : -x ∈ Metric.eball (0 : K) (expSeries K K).radius := by
      simpa [Metric.mem_eball, edist_dist] using hx
    rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul, ← mul_neg,
      ← nsmul_eq_mul, exp_nat_smul_of_mem_eball hneg, exp_neg_of_mem_ball K hx, inv_pow]

private theorem exp_dist_near :
    ∀ᶠ x : K in 𝓝 0, ‖exp x - (exp x)⁻¹‖ = ‖2 * x‖ := by
  obtain ⟨r, hr, hr'⟩ := smallExponentialSubalgebra (F := K) (A := K)
  obtain ⟨hb, hi⟩ := hr' r hr le_rfl
  obtain ⟨e, he⟩ := hi ⊤ (by simp)
  filter_upwards [Metric.closedBall_mem_nhds (0 : K) hr] with x hx
  have hy : -x ∈ Metric.closedBall (0 : K) r := by simpa using hx
  let a : ↥(Metric.closedBall (0 : K) r ∩ (↑(⊤ : Subalgebra K K) : Set K)) :=
    ⟨x, hx, by simp⟩
  let b : ↥(Metric.closedBall (0 : K) r ∩ (↑(⊤ : Subalgebra K K) : Set K)) :=
    ⟨-x, hy, by simp⟩
  have h : dist (e a : K) (e b : K) = dist (a : K) (b : K) := e.dist_eq a b
  rw [he a, he b, dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at h
  change ‖exp x - exp (-x)‖ = ‖x - -x‖ at h
  rwa [exp_neg_of_mem_ball K (hb hx), sub_neg_eq_add, ← two_mul] at h

end Exp

section Field
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

private theorem chart_properties :
    0 ∈ (scalarExpChart F).source ∧ 0 ∈ (scalarExpChart F).target ∧
    ∀ x : F, scalarExpChart F x = exp x - 1 := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  have h := (exponentialChart (F := F) (A := F) Set.univ isOpen_univ
    (Set.mem_univ _)).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

omit [CharZero F] in
private theorem equal_abs_of_equal_norm (x y : F) :
    letI := localNormedField F
    ‖x‖ = ‖y‖ → residueNormalizedAbsoluteValue F x = residueNormalizedAbsoluteValue F y := by
  let := localNormedField F
  intro h
  have hv := le_antisymm ((localNormedField_le F x y).mp h.le)
    ((localNormedField_le F y x).mp h.ge)
  have hn : FML.normalizedMultiplicativeValuation F x =
      FML.normalizedMultiplicativeValuation F y :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) hv
  change (WithZeroMulInt.toNNReal _ (FML.normalizedMultiplicativeValuation F x) : ℝ) =
    (WithZeroMulInt.toNNReal _ (FML.normalizedMultiplicativeValuation F y) : ℝ)
  rw [hn]

end Field

/-- The germ identities of `RationalCharacterLaws` on a split torus over a
characteristic-zero non-archimedean local field. -/
theorem rationalCharacterLaws : RationalCharacterLaws.{u} := by
  intro F _ _ _ _ _ I _
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let A := residueNormalizedAbsoluteValue F
  let l := 𝓝 (1 : Torus F I)
  let e := scalarExpChart F
  let x (i : I) (t : Torus F I) : F := (t i : F) - 1
  let H (i : I) (t : Torus F I) : F := e.symm (x i t)
  obtain ⟨hs, ht, he⟩ := chart_properties F
  have he₀ : e 0 = 0 := by simp [e, he]
  have hle : e.symm 0 = 0 := by simpa only [he₀] using e.left_inv hs
  have hxt (i : I) : Tendsto (x i) l (𝓝 0) := by
    simpa [x, l] using
      ((Units.continuous_val.comp (continuous_apply i)).tendsto (1 : Torus F I)).sub_const 1
  have hHt (i : I) : Tendsto (H i) l (𝓝 0) := by
    have h := (e.symm.continuousAt ht).tendsto.comp (hxt i)
    rw [hle] at h
    exact h
  have hExp : Tendsto (exp : F → F) (𝓝 0) (𝓝 1) := by
    have h := (e.continuousAt hs).tendsto.add_const 1
    simpa [e, he] using h
  have hpair (χ : I → ℚ) : Tendsto (logPairing F χ) l (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => (hHt i).const_mul (χ i : F))
    simp only [mul_zero, Finset.sum_const_zero] at h
    exact h
  have hb (χ : I → ℚ) : ∀ᶠ t in l, rationalBase F χ t = A (2 * logPairing F χ t) := by
    filter_upwards [(hpair χ).eventually exp_dist_near] with t h
    exact equal_abs_of_equal_norm F _ _ h
  refine ⟨fun χ => hExp.comp (hpair χ), ?_, ?_, hb, ?_⟩
  · intro χ ψ
    filter_upwards [(hpair χ).eventually exp_ball_mem, (hpair ψ).eventually exp_ball_mem]
      with t hχ hψ
    unfold rationalEval
    rw [← exp_add_of_mem_ball hχ hψ]
    simp only [logPairing, Pi.add_apply,
      Rat.cast_add, add_mul, Finset.sum_add_distrib]
  · intro m
    let f (i : I) (t : Torus F I) := (m i : F) * H i t
    have hf (i : I) : Tendsto (f i) l (𝓝 0) := by
      simpa [f] using (hHt i).const_mul (m i : F)
    have hi (i : I) : ∀ᶠ t in l, exp (f i t) = (t i : F) ^ m i := by
      filter_upwards [(hHt i).eventually (exp_int_near (m i)),
        (hxt i).eventually (e.open_target.mem_nhds ht)] with t hm hx
      have h : exp (H i t) = (t i : F) := by
        have heq : scalarExpChart F (H i t) = (t i : F) - 1 := e.right_inv hx
        rw [he] at heq
        exact sub_left_injective heq
      exact hm.trans (congrArg (· ^ m i) h)
    filter_upwards [exp_sum_near Finset.univ f hf, eventually_all.mpr hi] with t h h'
    simp only [rationalEval, logPairing, Rat.cast_intCast, eval, Units.coe_prod,
      Units.val_zpow_eq_zpow_val]
    exact h.trans (Finset.prod_congr rfl fun i _ => h' i)
  · intro χ q
    have hl (t : Torus F I) : logPairing F (q • χ) t = (q : F) * logPairing F χ t := by
      simp only [logPairing, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum, mul_assoc]
    filter_upwards [hb (q • χ), hb χ] with t h h'
    rw [h, h', hl, mul_left_comm (2 : F), map_mul]

end Langlands.Stabilization.Local.Weighted
