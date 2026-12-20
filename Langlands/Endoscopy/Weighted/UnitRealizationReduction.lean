import Langlands.Endoscopy.Weighted.UnitRealization
import Langlands.Endoscopy.Weighted.LogGermRigidityProof
import Langlands.Endoscopy.Weighted.WeightedShiftProof

/-! # Reduction of the realization of ordinary unit germs to its analytic and geometric inputs -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.Weighted.BasisRestriction

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s e m

/-- A power bound at one for each generator persists on the span. -/
theorem holder_span {X : Type*} [TopologicalSpace X] (x₀ : X) (d : X → ℝ) (e : ℝ)
    (G : Set (X → ℂ)) (hG : ∀ f ∈ G, ∃ C : ℝ, ∀ᶠ a in 𝓝 x₀, ‖f a - f x₀‖ ≤ C * d a ^ e) :
    ∀ g ∈ Submodule.span ℂ G, ∃ C : ℝ, ∀ᶠ a in 𝓝 x₀, ‖g a - g x₀‖ ≤ C * d a ^ e := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem f hf => exact hG f hf
  | zero => exact ⟨0, Eventually.of_forall fun a => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨C₁, h₁⟩ := hf
    obtain ⟨C₂, h₂⟩ := hg
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [h₁, h₂] with a ha hb
    calc ‖(f + g) a - (f + g) x₀‖ = ‖(f a - f x₀) + (g a - g x₀)‖ := by
          simp only [Pi.add_apply]; congr 1; ring
      _ ≤ ‖f a - f x₀‖ + ‖g a - g x₀‖ := norm_add_le _ _
      _ ≤ C₁ * d a ^ e + C₂ * d a ^ e := add_le_add ha hb
      _ = (C₁ + C₂) * d a ^ e := by ring
  | smul c f _ hf =>
    obtain ⟨C, h⟩ := hf
    refine ⟨‖c‖ * C, ?_⟩
    filter_upwards [h] with a ha
    calc ‖(c • f) a - (c • f) x₀‖ = ‖c‖ * ‖f a - f x₀‖ := by
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul]
      _ ≤ ‖c‖ * (C * d a ^ e) := mul_le_mul_of_nonneg_left ha (norm_nonneg c)
      _ = ‖c‖ * C * d a ^ e := by ring

/-- At a fixed degree, the chart estimate gives one exponent for all finite
combinations of chart values. -/
theorem chart_span_bound (hE : LogChartEstimateStatement.{r}) (F : Type r)
    [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F] [IsUltrametricDist F]
    [ProperSpace F] {I : Type} [Fintype I] (d : Torus F I → ℝ) (hd : IsRadius d) (D : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ g ∈ Submodule.span ℂ (chartFunctions d D),
      ∃ C : ℝ, ∀ᶠ a in 𝓝 1, ‖g a - g 1‖ ≤ C * d a ^ e := by
  obtain ⟨e, he, hEe⟩ := hE F D
  refine ⟨e, he, holder_span 1 d e _ ?_⟩
  rintro f ⟨L, b, hb, ⟨B, hB, hbd⟩, rfl⟩
  obtain ⟨C, hC, hz⟩ := hEe L (b 1) hb
  have hlim : Tendsto b (𝓝 1) (𝓝 (b 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) hbd ?_
    simpa using hd.2.const_mul B
  refine ⟨C * B ^ e, ?_⟩
  filter_upwards [hlim.eventually hz, hbd] with a ha hba
  calc ‖(L.value ∘ b) a - (L.value ∘ b) 1‖ = ‖L.value (b 1) - L.value (b a)‖ :=
        norm_sub_rev _ _
    _ ≤ C * ‖b a - b 1‖ ^ e := ha.2
    _ ≤ C * (B * d a) ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hba he.le) hC.le
    _ = C * B ^ e * d a ^ e := by rw [Real.mul_rpow hB.le (hd.1 a)]; ring

/-- Compact values: reduce to chart values, estimate them with a common
exponent, and compare the split radius with the coordinate radius. -/
theorem compactValue_of (hT : CompactTermsStatement.{r,m}) (hR : SplitRadiusStatement.{r})
    (hE : LogChartEstimateStatement.{r}) : CompactValueStatement.{r,m} := by
  intro F _ _ _ _ _ I _ S f z hf
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := LocalGalois.localNormedField_ultrametric F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨D, g, hg, hfg, hz⟩ := hf
  obtain ⟨t, ht, hrad⟩ := hR F
  obtain ⟨hd, hdt⟩ := hrad I
  set d := fun a : Torus F I => ‖splitParameters a - splitParameters (1 : Torus F I)‖
  obtain ⟨g', hg', hgg⟩ := hT F I D g hg
  obtain ⟨e, he, hspan⟩ := chart_span_bound hE F d hd D
  obtain ⟨C, hC⟩ := hspan g' hg'
  have h1 : g' 1 = z := hgg.self_of_nhds.symm.trans hz
  have hgt : Tendsto g' (𝓝 1) (𝓝 z) := by
    rw [← h1, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) hC ?_
    have h0 : Tendsto (fun a => d a ^ e) (𝓝 1) (𝓝 0) := by
      simpa [Real.zero_rpow he.ne'] using hd.2.rpow_const (Or.inr he.le)
    simpa using h0.const_mul C
  refine ⟨(hgt.mono_left nhdsWithin_le_nhds).congr' ?_, ?_⟩
  · have hev : ∀ᶠ a in 𝓝 (1 : Torus F I), a ∈ positions F S → g' a = f a := by
      filter_upwards [hfg, hgg] with a h₁ h₂ hS
      exact h₂.symm.trans (h₁ hS).symm
    exact eventually_nhdsWithin_iff.mpr hev
  · refine ⟨t⁻¹ * e, max C 1, mul_pos (inv_pos.mpr ht) he,
      lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
    filter_upwards [hC, hfg, hgg, hdt] with a ha h₁ h₂ hda hS
    have hS0 : 0 ≤ coordinateRadius a :=
      Finset.sum_nonneg fun i _ => AbsoluteValue.nonneg _ _
    have hdr : d a ≤ coordinateRadius a ^ t⁻¹ := by
      calc d a = (d a ^ t) ^ t⁻¹ := (Real.rpow_rpow_inv (hd.1 a) ht.ne').symm
        _ ≤ coordinateRadius a ^ t⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hd.1 a) _) hda (inv_nonneg.mpr ht.le)
    have hpow : d a ^ e ≤ coordinateRadius a ^ (t⁻¹ * e) := by
      calc d a ^ e ≤ (coordinateRadius a ^ t⁻¹) ^ e := Real.rpow_le_rpow (hd.1 a) hdr he.le
        _ = coordinateRadius a ^ (t⁻¹ * e) := (Real.rpow_mul hS0 _ _).symm
    rw [← h1, h₁ hS, h₂, norm_sub_rev]
    calc ‖g' a - g' 1‖ ≤ C * d a ^ e := ha
      _ ≤ max C 1 * d a ^ e :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hd.1 a) e)
      _ ≤ max C 1 * coordinateRadius a ^ (t⁻¹ * e) :=
          mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one (le_max_right _ _))

/-- A character restricting to a root of the smaller center takes values
different from `1` in general position and from `-1` near one. -/
theorem restrictedAvoidance : RestrictedAvoidanceStatement.{r} := by
  intro F _ _ _ _ _ I K _ _ t S α ⟨β, hβ, hαβ⟩
  let := LocalGalois.localNormedField F
  have hc : Continuous fun b : Torus F K => ((eval β b : Fˣ) : F) := by
    unfold eval
    exact Units.continuous_val.comp
      (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _)
  have hne : (1 : F) ≠ -1 := by
    intro h
    have h2 : (2 : F) = 0 := by linear_combination h
    exact two_ne_zero h2
  have hnear : ∀ᶠ b in 𝓝 (1 : Torus F K), ((eval β b : Fˣ) : F) ≠ -1 := by
    have h1 := hc.tendsto 1
    simp only [eval, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one] at h1
    exact h1.eventually (isOpen_ne.mem_nhds hne)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear, self_mem_nhdsWithin]
    with b hb hpos
  rw [hαβ b]
  intro h
  have h1 : eval β b ≠ 1 := hpos β hβ
  have hsq : ((eval β b : Fˣ) : F) * ((eval β b : Fˣ) : F) = 1 := by
    have := congrArg (fun x : Fˣ => ((eval β b * x : Fˣ) : F)) h
    simpa using this
  have hfac : (((eval β b : Fˣ) : F) - 1) * (((eval β b : Fˣ) : F) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact h1 (Units.ext (sub_eq_zero.mp h0))
  · exact hb (eq_neg_of_add_eq_zero_left h0)

namespace WeightedDescent

variable {I : Type} [Fintype I] {F : Type r} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {S : Finset (I → ℤ)} {A : Tests.{u,v}} {W : WeightedDescent A S}
  [SemilatticeSup W.diagram.Ambient] [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]

/-- The signed basis formulas on both centers and their restriction identify
the induced coefficient with the second basis sum, at every point. -/
theorem RestrictedBases.inducedCoefficient_eq (hS : SignedBasisStatement.{e,r})
    (hR : RestrictionStatement.{0,e,r}) (P : W.FlatData.{u,v,e})
    {shift : Torus F I → Module.End ℂ (Dist A)} {γ : Dist A} {L : W.diagram.Ambient}
    (Q : InducedFamily (W := W) shift γ L) {R : W.diagram.Ambient} {k : BasisSum Q.roots}
    (hLR : L ≤ R) (hB : RestrictedBases P Q R k) (b : Torus F Q.K) :
    P.D.inducedCoefficient L R (W.coeff γ (Q.t b)) = k.value b := by
  obtain ⟨Ω, Ω', x, y, q, c, d, χ, ψ, flats, project, restrict, rho, original, induced⟩ := hB
  obtain ⟨h, hk⟩ := induced
  rw [hk b, hS P.E Ω' Q.K _ y d ψ Q.roots h F b,
    ← hR W.diagram.Ambient P.E P.D L R hLR Ω Ω' q x y c d flats project rho I Q.K χ ψ F
      (Q.t b) b (fun i hi => restrict i hi b)]
  unfold LeviSpaces.inducedCoefficient
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hd : P.D.d R L B = 0
  · simp [hd]
  · obtain ⟨h', hB'⟩ := original B hd
    rw [hB' (Q.t b), hS P.E Ω I _ x c χ (W.diagram.roots B) h' F (Q.t b)]

end WeightedDescent

/-- The coefficient identity and the specialization criterion, from compact
values, the signed basis formulas and the descent of orbital rows. -/
theorem orbitCharts_of (hC : CompactValueStatement.{r,m}) (hS : SignedBasisStatement.{e,r})
    (hR : RestrictionStatement.{0,e,r}) (hO : OrbitRowStatement.{u,v,0,e}) :
    OrbitChartsStatement.{u,v,r,s,e,m} := by
  intro F _ _ _ _ _ I _ S A W _ _ _ P shift γ L
  refine ⟨fun Q R k hLR hB b =>
    WeightedDescent.RestrictedBases.inducedCoefficient_eq hS hR P Q hLR hB b, ?_⟩
  intro H ⟨hrows, Q, k, hbases, hroots, hsliced, hcompact⟩
  refine ⟨?_, Q, ?_, ?_⟩
  · filter_upwards [hrows] with a ha R B hRH hd
    have hBR : B ≤ R := ((P.D.d_ne_zero_iff R L B).mp hd).2.1
    exact hO W.diagram.Ambient P.E P.D B H R hBR hRH (W.target R) (W.target B) (P.J R H)
      (P.J B) _ (ha R B hRH hd)
  · have havoid : ∀ R B, ∀ α ∈ W.diagram.roots B, ∀ᶠ b in 𝓝[positions F Q.roots] 1,
        L ≤ R → R ≤ H → P.D.d R L B ≠ 0 → B ≠ ⊥ →
          eval α (Q.t b) ≠ (eval α (Q.t b))⁻¹ := by
      intro R B α hα
      by_cases hc : L ≤ R ∧ R ≤ H ∧ P.D.d R L B ≠ 0 ∧ B ≠ ⊥
      · obtain ⟨hLR, hRH, hd, hB⟩ := hc
        exact (restrictedAvoidance F I Q.K Q.t Q.roots α
          (hroots R hLR hRH B hd hB α hα)).mono fun b hb _ _ _ _ => hb
      · exact Eventually.of_forall fun b h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ hc
    have hall : ∀ᶠ b in 𝓝[positions F Q.roots] 1, ∀ R B, ∀ α ∈ W.diagram.roots B,
        L ≤ R → R ≤ H → P.D.d R L B ≠ 0 → B ≠ ⊥ →
          eval α (Q.t b) ≠ (eval α (Q.t b))⁻¹ :=
      eventually_all.mpr fun R => eventually_all.mpr fun B =>
        (eventually_all_finset _).mpr (havoid R B)
    filter_upwards [hsliced, hall] with b h₁ h₂ R hLR hRH
    exact ⟨h₁ R hLR hRH, fun B hd hB α hα => h₂ R B α hα hLR hRH hd hB⟩
  · intro i
    refine (hC F Q.K Q.roots _ _ (hcompact i)).1.congr fun b => ?_
    refine Finset.sum_congr rfl fun R hmem => ?_
    obtain ⟨hLR, hRH⟩ := (Finset.mem_filter.mp hmem).2
    obtain ⟨hB⟩ := hbases R hLR hRH
    rw [WeightedDescent.RestrictedBases.inducedCoefficient_eq hS hR P Q hLR hB b]

/-- Compact values give the generic limits, the estimate and the compact
reduction. Orbit charts give specialization, hence descent. The ordinary
shift recursion gives the expansion. -/
theorem unitGerms_of (hC : CompactValueStatement.{r,m}) (hO : OrbitChartsStatement.{u,v,r,s,e,m})
    (hD : InducedDescentStatement.{u,v,r,s,e}) : UnitGermsStatement.{u,v,r,s,e,m} := by
  intro F _ _ _ _ _ I _ S hsep A W _ _ _ P shift hval hcharts hgen
  have hlim : ∀ γ ∈ W.generators, ∀ T, Tendsto (W.deformation shift γ T)
      (𝓝[positions F S] 1) (𝓝 ((W.form T).r γ)) :=
    fun γ hγ T => (hC F I S _ _ (hval γ hγ T)).1
  have hspec : ∀ γ ∈ W.generators, ∀ H l,
      P.Specializes.{u,v,r,s,e} shift γ H (W.diagram.larger H l) :=
    fun γ hγ H l => (hO F I S A W P shift γ (W.diagram.larger H l)).2 H (hcharts γ hγ H l)
  have hdesc : W.Descends := (hD F I S hsep A W P shift hlim hspec).2
  have hspace : ∀ a, ∀ γ ∈ W.space, shift a γ ∈ W.space := fun a γ hγ =>
    (Submodule.span_le.mpr fun δ hδ => hgen a δ hδ : W.space ≤ W.space.comap (shift a)) hγ
  have hest : W.Estimate shift coordinateRadius := fun γ hγ h =>
    (hC F I S _ _ (hval γ hγ h)).2
  have hreal : W.Realizes (W.form W.top) shift coordinateRadius := ⟨rfl, hdesc, hest, hspace⟩
  refine ⟨fun γ hγ h => ⟨?_, hlim γ hγ h⟩, hreal, ?_⟩
  · obtain ⟨D, g, hg, hfg, -⟩ := hval γ hγ h
    exact ⟨D, g, hg, hfg⟩
  · exact (weightedShift.{u,v,0,r}.1 F I S coordinateRadius (radialUniqueness F I).1 A
      (W.form W.top) W shift hreal).2

/-- The four assertions from the chart, basis, orbit row and specialization inputs. -/
theorem unitRealization_of (hT : CompactTermsStatement.{r,m}) (hR : SplitRadiusStatement.{r})
    (hE : LogChartEstimateStatement.{r}) (hS : SignedBasisStatement.{e,r})
    (hB : RestrictionStatement.{0,e,r}) (hO : OrbitRowStatement.{u,v,0,e})
    (hD : InducedDescentStatement.{u,v,r,s,e}) : UnitRealizationStatement.{u,v,r,s,e,m} :=
  have hC := compactValue_of hT hR hE
  ⟨hC, restrictedAvoidance, orbitCharts_of hC hS hB hO,
    unitGerms_of hC (orbitCharts_of hC hS hB hO) hD⟩

end Langlands.Endoscopy.Weighted.Unramified
