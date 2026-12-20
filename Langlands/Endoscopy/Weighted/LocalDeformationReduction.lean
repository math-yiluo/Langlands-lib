import Langlands.Endoscopy.Weighted.LocalDeformation
import Langlands.Endoscopy.Weighted.LogGermRigidityProof
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullbackProof
import Langlands.Endoscopy.Weighted.WeightedShiftProof

/-! # Compact reduction, split radius and separation in the local weighted deformation -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.CharZeroLocalField Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s

section Compact

variable {F : Type r} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
  [ProperSpace F] {I : Type} [Fintype I] {D : ℕ}

/-- One compact outer integral agrees near one with a finite combination of
chart values. -/
theorem compactTerm_chart {f : Torus F I → ℂ} (hf : f ∈ compactTerms.{r,s} F I D) :
    ∃ g ∈ Submodule.span ℂ (chartFunctions
        (fun a : Torus F I => ‖splitParameters a - splitParameters (1 : Torus F I)‖) D),
      f =ᶠ[𝓝 1] g := by
  classical
  obtain ⟨L, j, Y, _, _, _, _, ν, _, u, hnv, hloc, rfl⟩ := hf
  let b : Torus F I → L.J → F := fun a => splitParameters a ∘ j
  have hKm : MeasurableSet L.K := L.compact.isClosed.measurableSet
  -- local constancy in the outer parameter, uniformly on the compact product
  have hU : ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ p ∈ (Set.univ : Set Y) ×ˢ L.K,
      u a p.1 p.2 = u 1 p.1 p.2 := by
    apply (isCompact_univ.prod L.compact).eventually_forall_of_forall_eventually
    rintro ⟨y, x⟩ ⟨-, hx⟩
    have h1 := hloc y x hx
    have hc : Tendsto (fun w : Torus F I × (Y × (L.ι → F)) => ((1 : Torus F I), w.2))
        (𝓝 (1, y, x)) (𝓝 (1, y, x)) :=
      (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
    filter_upwards [h1, hc.eventually h1] with w hw1 hw2
    exact hw1.trans hw2.symm
  -- each fibre value is locally constant in the compact variable
  have hx1 : ∀ y, ∀ x ∈ L.K, ∀ᶠ x' in 𝓝 x, u 1 y x' = u 1 y x := by
    intro y x hx
    have hc : Tendsto (fun x' : L.ι → F => ((1 : Torus F I), y, x')) (𝓝 x) (𝓝 (1, y, x)) :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto' _ _ rfl
    exact hc.eventually (hloc y x hx)
  let Ψ : Y → (L.ι → F) → ℂ := fun y => L.K.indicator (u 1 y)
  have hΨ : IsLocallyConstant Ψ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have h : ∀ᶠ y' in 𝓝 y, ∀ x ∈ L.K, u 1 y' x = u 1 y x := by
      apply L.compact.eventually_forall_of_forall_eventually
      intro x hx
      have h1 := hloc y x hx
      have hc1 : Tendsto (fun z : Y × (L.ι → F) => ((1 : Torus F I), z)) (𝓝 (y, x))
          (𝓝 (1, y, x)) := (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
      have hc2 : Tendsto (fun z : Y × (L.ι → F) => ((1 : Torus F I), y, z.2)) (𝓝 (y, x))
          (𝓝 (1, y, x)) :=
        (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).tendsto' _ _ rfl
      filter_upwards [hc1.eventually h1, hc2.eventually h1] with z hz1 hz2
      exact hz1.trans hz2.symm
    filter_upwards [h] with y' hy'
    funext x
    by_cases hx : x ∈ L.K
    · simp only [Ψ, Set.indicator_of_mem hx, hy' x hx]
    · simp only [Ψ, Set.indicator_of_notMem hx]
  have hcu : ∀ y, ContinuousOn (u 1 y) L.K := fun y x hx =>
    (continuousAt_const.congr ((hx1 y x hx).mono fun x' h => h.symm)).continuousWithinAt
  have hcont : ∀ y, ContinuousOn (Ψ y) L.K := fun y =>
    (hcu y).congr fun x hx => Set.indicator_of_mem hx _
  have hmeas : ∀ y, Measurable (Ψ y) := by
    intro y
    change Measurable (L.K.indicator (u 1 y))
    rw [← Set.piecewise_eq_indicator]
    exact (hcu y).measurable_piecewise continuousOn_const hKm
  let c : ((L.ι → F) → ℂ) → Torus F I → ℂ := fun ψ a =>
    ∫ x in L.K, logIntegrand L.absolute (fun z => L.φ z * ψ z) (L.norms (b a)) x ∂L.μ
  have hchart : ∀ y, c (Ψ y) ∈ chartFunctions
      (fun a : Torus F I => ‖splitParameters a - splitParameters (1 : Torus F I)‖) D := by
    intro y
    obtain ⟨B₂, h₂⟩ := L.compact.exists_bound_of_continuousOn (hcont y)
    -- the same chart with the test multiplied by the fibre value
    let L' : LogChart F D :=
      { L with
        φ := fun z => L.φ z * Ψ y z
        measurable := L.measurable.mul (hmeas y)
        bounded := by
          obtain ⟨B₁, h₁⟩ := L.bounded
          refine ⟨B₁ * B₂, fun x hx => ?_⟩
          rw [norm_mul]
          exact mul_le_mul (h₁ x hx) (h₂ x hx) (norm_nonneg _)
            ((norm_nonneg _).trans (h₁ x hx)) }
    refine ⟨L', b, hnv, ⟨1, one_pos, Eventually.of_forall fun a => ?_⟩, rfl⟩
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
    exact norm_le_pi_norm (splitParameters a - splitParameters 1) (j k)
  set T := hΨ.range_finite.toFinset
  let g : Torus F I → ℂ := ∑ ψ ∈ T, ν.real (Ψ ⁻¹' {ψ}) • c ψ
  refine ⟨g, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun ψ hψ => ?_
    obtain ⟨y, rfl⟩ := (Set.Finite.mem_toFinset _).mp hψ
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (hchart y))
  · filter_upwards [hU] with a ha
    have h1 : ∀ y, ∫ x in L.K, logIntegrand L.absolute (fun z => L.φ z * u a y z)
        (L.norms (splitParameters a ∘ j)) x ∂L.μ = c (Ψ y) a := by
      intro y
      refine setIntegral_congr_fun hKm fun x hx => ?_
      simp only [logIntegrand, Ψ, b, Set.indicator_of_mem hx, ha (y, x) ⟨trivial, hx⟩]
    have h2 : ∀ y, c (Ψ y) a = ∑ ψ ∈ T, (Ψ ⁻¹' {ψ}).indicator (fun _ => c ψ a) y := by
      intro y
      rw [Finset.sum_eq_single (Ψ y)]
      · rw [Set.indicator_of_mem (show y ∈ Ψ ⁻¹' {Ψ y} from rfl)]
      · intro ψ _ hne
        exact Set.indicator_of_notMem (fun h => hne h.symm) _
      · intro h
        exact (h ((Set.Finite.mem_toFinset _).mpr (Set.mem_range_self y))).elim
    simp only [h1, h2]
    rw [integral_finsetSum]
    · simp only [g, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      exact integral_indicator_const _ (hΨ.isOpen_fiber ψ).measurableSet
    · intro ψ _
      exact (integrable_const _).indicator (hΨ.isOpen_fiber ψ).measurableSet

/-- Finite combinations of compact outer integrals reduce near one to finite
combinations of chart values of the same degree. -/
theorem compactTermsReduction : CompactTermsStatement.{r,s} := by
  intro F _ _ _ _ _ I _ D f hf
  induction hf using Submodule.span_induction with
  | mem f hf => exact compactTerm_chart hf
  | zero => exact ⟨0, zero_mem _, EventuallyEq.rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', hf', hff⟩ := hf
    obtain ⟨g', hg', hgg⟩ := hg
    exact ⟨f' + g', add_mem hf' hg', hff.add hgg⟩
  | smul c f _ hf =>
    obtain ⟨f', hf', hff⟩ := hf
    exact ⟨c • f', Submodule.smul_mem _ c hf', hff.const_smul c⟩

end Compact

/-- The split radius and the residue-normalized coordinate radius. -/
theorem splitRadius : SplitRadiusStatement.{r} := by
  intro F _ _ _ _
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_ultrametric F
  obtain ⟨habs, t, ht, hpow⟩ := Langlands.HarmonicAnalysis.haarAbsoluteValueComparison.{r} F
  have hres : ∀ x : F, residueNormalizedAbsoluteValue F x = ‖x‖ ^ t := fun x =>
    (habs x).symm.trans (hpow x)
  refine ⟨t, ht, fun I _ => ?_⟩
  intro d
  have hcont : Continuous (splitParameters (F := F) (I := I)) := by
    refine continuous_pi fun k => ?_
    cases k with
    | inl i =>
      simp only [splitParameters, Sum.elim_inl]
      exact Units.continuous_val.comp (continuous_apply i)
    | inr i =>
      simp only [splitParameters, Sum.elim_inr]
      have h : (fun a : Torus F I => ((a i : Fˣ) : F)⁻¹) = fun a => (((a i)⁻¹ : Fˣ) : F) := by
        funext a
        simp
      rw [h]
      exact Units.continuous_coe_inv.comp (continuous_apply i)
  refine ⟨⟨fun a => norm_nonneg _, ?_⟩, ?_⟩
  · have hc : Continuous d := (hcont.sub continuous_const).norm
    simpa [d] using hc.tendsto 1
  have hev : ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ i, ‖((a i : Fˣ) : F) - 1‖ < 1 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun a : Torus F I => ‖((a i : Fˣ) : F) - 1‖ :=
      ((Units.continuous_val.comp (continuous_apply i)).sub continuous_const).norm
    have h := hc.tendsto 1
    simp only [Pi.one_apply, Units.val_one, sub_self, norm_zero] at h
    exact h.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [hev] with a ha
  have hS : 0 ≤ coordinateRadius a := Finset.sum_nonneg fun i _ => AbsoluteValue.nonneg _ _
  have hcoord : ∀ i, ‖((a i : Fˣ) : F) - 1‖ ≤ coordinateRadius a ^ t⁻¹ := by
    intro i
    have h1 : ‖((a i : Fˣ) : F) - 1‖ ^ t ≤ coordinateRadius a := by
      rw [← hres]
      exact Finset.single_le_sum
        (f := fun i => residueNormalizedAbsoluteValue F (((a i : Fˣ) : F) - 1))
        (fun i _ => AbsoluteValue.nonneg _ _) (Finset.mem_univ i)
    calc ‖((a i : Fˣ) : F) - 1‖ = (‖((a i : Fˣ) : F) - 1‖ ^ t) ^ t⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg _) ht.ne').symm
      _ ≤ coordinateRadius a ^ t⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (inv_nonneg.mpr ht.le)
  have hd : d a ≤ coordinateRadius a ^ t⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hS _)).mpr fun k => ?_
    cases k with
    | inl i => simpa [splitParameters] using hcoord i
    | inr i =>
      have hx0 : ((a i : Fˣ) : F) ≠ 0 := (a i).ne_zero
      have hnorm : ‖((a i : Fˣ) : F)‖ = 1 := by
        have h1 : ‖((a i : Fˣ) : F) - 1‖ ≠ ‖(1 : F)‖ := by
          rw [norm_one]
          exact (ha i).ne
        have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
        rw [sub_add_cancel, norm_one] at h2
        rw [h2]
        exact max_eq_right (ha i).le
      have h : ‖((a i : Fˣ) : F)⁻¹ - 1‖ = ‖((a i : Fˣ) : F) - 1‖ := by
        rw [show ((a i : Fˣ) : F)⁻¹ - 1 = ((a i : Fˣ) : F)⁻¹ * (1 - ((a i : Fˣ) : F)) by
          rw [mul_sub, mul_one, inv_mul_cancel₀ hx0], norm_mul, norm_inv, hnorm, inv_one,
          one_mul, norm_sub_rev]
      simpa [splitParameters, h] using hcoord i
  calc d a ^ t ≤ (coordinateRadius a ^ t⁻¹) ^ t := Real.rpow_le_rpow (norm_nonneg _) hd ht.le
    _ = coordinateRadius a := Real.rpow_inv_rpow hS ht.ne'

/-- Separation of constants on the source and, by pullback, on the target. -/
theorem pairedSeparation : PairedSeparationStatement.{r} := by
  intro F _ _ _ _ _ I J _ _ S S' D hp hS hT
  have hsep := constantSeparation F I S hp hS
  refine ⟨hsep, ?_⟩
  have htw := twistPullback F I J S S' D hT
  obtain ⟨hcont, ⟨b, m, hroot⟩, -⟩ := htw
  have hct := (logPullback F I J S S' (torusMap D) b m hcont hroot).2.2
  intro c v hv he
  have h0 : HasConstantTerm S' (fun _ => c) 0 := ⟨v, hv, by simpa using he⟩
  obtain ⟨w, hw, hgen⟩ := hct _ 0 h0
  exact hsep c w hw (by simpa [Function.comp_def] using hgen)

/-- The local realization, given the chart realization criterion. -/
theorem localRealization_of (hchart : ChartRealizationStatement.{u,v,r}) :
    LocalRealizationStatement.{u,v,r,s} := by
  intro F _ _ _ _ _ I _ S hsep A R W shift htop hrows hred hstab
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := LocalGalois.localNormedField_ultrametric F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨t, ht, hrad⟩ := splitRadius.{r} F
  obtain ⟨hd, hdt⟩ := hrad I
  set d := fun a : Torus F I => ‖splitParameters a - splitParameters (1 : Torus F I)‖
  have hin : W.InCharts shift d := by
    intro γ hγ h
    obtain ⟨⟨D, f, hf, hgen⟩, hlim⟩ := hred γ hγ h
    obtain ⟨g, hg, hfg⟩ := compactTermsReduction.{r,s} F I D f hf
    refine ⟨⟨D, g, hg, ?_⟩, hlim⟩
    filter_upwards [hgen, hfg] with a h1 h2 hS
    exact (h1 hS).trans h2
  have hreal := hchart F I S d hd hsep A W shift hrows hin hstab
  have hest : W.Estimate shift coordinateRadius := by
    intro γ hγ h
    obtain ⟨e, C, he, hC, hb⟩ := hreal.2.2.1 γ hγ h
    refine ⟨t⁻¹ * e, C, mul_pos (inv_pos.mpr ht) he, hC, ?_⟩
    filter_upwards [hb, hdt] with a hba hda hgen
    refine (hba hgen).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have hS : 0 ≤ coordinateRadius a := Finset.sum_nonneg fun i _ => AbsoluteValue.nonneg _ _
    have h1 : d a ≤ coordinateRadius a ^ t⁻¹ := by
      calc d a = (d a ^ t) ^ t⁻¹ := (Real.rpow_rpow_inv (hd.1 a) ht.ne').symm
        _ ≤ coordinateRadius a ^ t⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hd.1 a) _) hda (inv_nonneg.mpr ht.le)
    calc d a ^ e ≤ (coordinateRadius a ^ t⁻¹) ^ e := Real.rpow_le_rpow (hd.1 a) h1 he.le
      _ = coordinateRadius a ^ (t⁻¹ * e) := (Real.rpow_mul hS _ _).symm
  have hR : W.Realizes R shift coordinateRadius :=
    ⟨htop, hreal.2.1, hest, hreal.2.2.2⟩
  exact ⟨hR, (ordinaryShift_of logarithmicDescent.{r} F I S coordinateRadius
    (radialUniqueness F I).1 A R W shift hR).2⟩

/-- The four assertions, given the chart realization criterion. -/
theorem localDeformation_of (hchart : ChartRealizationStatement.{u,v,r}) :
    LocalDeformationStatement.{u,v,r,s} :=
  ⟨compactTermsReduction, splitRadius, pairedSeparation, localRealization_of hchart⟩

end Langlands.Endoscopy.Weighted.Unramified
