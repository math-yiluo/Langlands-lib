import Langlands.Analysis.ShrinkingSupportIntegral
import Langlands.Representation.RealReductive.CompactCartanOrbitalIntegration

/-! # The compact limit of a Cartan approximate identity -/

noncomputable section

open Filter Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}
  [MeasurableSpace (R.cartanSubgroup h)] [BorelSpace (R.cartanSubgroup h)]

/-- In the compact pairing, concentration at a regular compact Cartan point introduces
the inverse split Jacobian in addition to the inverse Cartan Haar mass. -/
theorem tendsto_integral_maximalCompact_mul_cartanFiberSum
    (hTop : R.zeroGroup = ⊤) (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h)
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {t : R.cartanSubgroup h} (ht : R.IsRegular (t : G)) {b : ℕ → A → ℝ}
    (hb : ∀ n, Continuous (b n)) (hb0 : ∀ n a, 0 ≤ b n a)
    (hc : ∀ n, HasCompactSupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)))
    (hreg : ∀ n, ∀ s ∈ tsupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)),
      R.IsRegular (s : G))
    (h1 : ∀ n, ∫ s : R.cartanSubgroup h,
      b n (R.toUnits (s : G) : A) * |R.weylDiscriminant (s : G)| ∂μH = 1)
    (hs : ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop,
      tsupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)) ⊆ U)
    {φ : G → ℂ} (hφ : Continuous (fun k : R.maximalCompact => φ k))
    (hφInv : ∀ k x : R.maximalCompact, φ ((k : G) * x * (k : G)⁻¹) = φ x) :
    Tendsto (fun n => ∫ k : R.maximalCompact, φ k *
      (R.cartanFiberSum hR hh.1 (b n) ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ : ℂ)
      ∂R.maximalCompactHaar) atTop
      (𝓝 (((μH univ).toReal : ℂ)⁻¹ *
        ((R.compactSplitJacobian (R.cartanSubgroupToMaximalCompact hh t) : ℂ)⁻¹ * φ t))) := by
  let c (n : ℕ) (s : R.cartanSubgroup h) : ℝ := b n (R.toUnits (s : G) : A)
  let d (s : R.cartanSubgroup h) := |R.weylDiscriminant (s : G)|
  let w (n : ℕ) (s : R.cartanSubgroup h) := c n s * d s
  let j (s : R.cartanSubgroup h) := R.compactSplitJacobian (R.cartanSubgroupToMaximalCompact hh s)
  let f (s : R.cartanSubgroup h) : ℂ := (j s : ℂ)⁻¹ * φ s
  let U : Set (R.cartanSubgroup h) := {s | 0 < j s}
  have hj : Continuous j := R.continuous_compactSplitJacobian.comp
    (R.continuous_cartanSubgroupToMaximalCompact hh)
  have hU : IsOpen U := isOpen_lt continuous_const hj
  have hjpos (s : R.cartanSubgroup h) (hr : R.IsRegular (s : G)) : 0 < j s := by
    apply R.compactSplitJacobian_pos
    change R.fixedSubalgebra (s : G) ≤ _
    rw [← R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hr hh.1 s.property]
    exact hh.2
  have hφH : Continuous (fun s : R.cartanSubgroup h => φ s) :=
    hφ.comp (R.continuous_cartanSubgroupToMaximalCompact hh)
  have hf : ContinuousOn f U := ((Complex.continuous_ofReal.comp hj).continuousOn.inv₀
    (fun s hs' => Complex.ofReal_ne_zero.mpr (ne_of_gt hs'))).mul hφH.continuousOn
  have hcd : Continuous d := R.continuous_weylDiscriminant.abs.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have hcc (n : ℕ) : Continuous (c n) := (hb n).comp
    (Units.continuous_val.comp (R.isEmbedding.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  have hw (n : ℕ) : Continuous (w n) := (hcc n).mul hcd
  have hwc (n : ℕ) : HasCompactSupport (w n) := (hc n).mul_right
  have hws (V : Set (R.cartanSubgroup h)) (hV : V ∈ 𝓝 t) :
      ∀ᶠ n in atTop, tsupport (w n) ⊆ V :=
    (hs V hV).mono fun _ hn => tsupport_mul_subset_left.trans hn
  have hlim := Langlands.Analysis.tendsto_integral_smul_of_shrinking_support
    μH hU (hjpos t ht) hf hw hwc (fun n s => mul_nonneg (hb0 n _) (abs_nonneg _)) h1 hws
  have hr (n : ℕ) (s : R.cartanSubgroup h) (hb' : c n s ≠ 0) : R.IsRegular (s : G) :=
    hreg n s (subset_tsupport _ hb')
  refine (tendsto_const_nhds.mul hlim).congr' (Eventually.of_forall fun n => ?_)
  change _ = ∫ k : R.maximalCompact, φ k *
    (R.cartanFiberSum hR hh.1 (b n) ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ : ℂ)
    ∂R.maximalCompactHaar
  rw [R.integral_maximalCompact_mul_cartanFiberSum hTop hR hh μH (hb n) (hr n) hφ hφInv]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun s => ?_)
  rw [Complex.real_smul]
  change ((c n s * d s : ℝ) : ℂ) * ((j s : ℂ)⁻¹ * φ s) =
    ((c n s * |R.compactCartanDenominator hh s| : ℝ) : ℂ) * φ s
  by_cases hn : c n s = 0
  · simp [hn]
  have hj' := hjpos s (hr n s hn)
  have hne : (j s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hj')
  have hd : d s = |R.compactCartanDenominator hh s| * j s := by
    change |R.weylDiscriminant (s : G)| = _
    rw [R.weylDiscriminant_eq_compactCartanDenominator_mul hTop hR hh, abs_mul,
      abs_of_pos hj']
  rw [hd]
  push_cast
  field_simp

end Langlands.RealReductive.RealReductiveGroup
