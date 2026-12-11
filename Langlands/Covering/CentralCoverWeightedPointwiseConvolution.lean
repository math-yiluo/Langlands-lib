import Langlands.Covering.CentralCoverWeightedHilbertRealization
import Langlands.Covering.CentralCoverWeightedRegionDomination

/-! # Pointwise weighted right convolution on a finite central covering -/

noncomputable section
set_option autoImplicit false

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Covering.CentralCover

open Langlands.Global AdelicGroupPoints LeftCosetSpace WeightedSiegel RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

local instance pointwiseConvolutionMeasurableSpace : MeasurableSpace E := borel E
local instance pointwiseConvolutionBorelSpace : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "μA" => (Measure.haar : Measure A)
local notation "μE" => coverHaarMeasure hπ
local notation "X" => LeftCosetSpace σ.range
local notation "qE" => LeftCosetSpace.mk σ.range
local notation "qA" => LeftCosetSpace.mk (rationalSubgroup F G)
local notation "proj" => rationalQuotientProjection hσ

include hσ in
private theorem coverSupportMeasure_le_of_base (ell : RealCharacterDual F P → ℝ)
    (hell : Continuous ell) (S : Set (RealCharacterDual F P))
    (hS : @MeasurableSet _ (borel _) S)
    (x : E) (C : Set E) (hC : IsCompact C) (c : ℝ≥0∞)
    (hdom : Measure.map (fun a : A => qA (π x * a)) ((μA).restrict (π '' C)) ≤
      c • automorphicMeasure F p hK ell (domainHeight F p hK ⁻¹' S)) :
    Measure.map (fun a : E => qE (x * a)) ((μE).restrict C) ≤
      c • coverAutomorphicMeasure hK hπ σ ell S := by
  have hπc := hπ.isCoveringMap.continuous
  have hπm : Measurable π := hπc.measurable
  have hP : Measurable proj := measurable_from_quotient.mpr ((measurable_mk _).comp hπm)
  let C₀ := π '' C
  have hC₀ : MeasurableSet C₀ := (hC.image hπc).isClosed.measurableSet
  let m := (μE).restrict (π ⁻¹' C₀)
  let o := fun a : E => qE (x * a)
  let o₀ := fun a : A => qA (π x * a)
  have ho : Measurable o := (measurable_mk _).comp (continuous_const_mul x).measurable
  have ho₀ : Measurable o₀ := (measurable_mk _).comp (continuous_const_mul (π x)).measurable
  have hs : C ⊆ π ⁻¹' C₀ := fun a ha => mem_image_of_mem π ha
  refine (Measure.map_mono (Measure.restrict_mono_set μE hs) ho).trans ?_
  apply coverQuotient_measure_le_of_map_le hπ hσ
  · intro k
    let t := fun a : E => a * (k : E)
    let R := rightTranslate σ.range (k : E)
    have hR : Measurable R := measurable_from_quotient.mpr
      ((measurable_mk _).comp (continuous_mul_const (k : E)).measurable)
    let : (coverHaarMeasure hπ).IsHaarMeasure := isHaarMeasure_coverHaarMeasure hπ
    have ht : MeasurePreserving t μE μE := by
      have he : t = (fun a : E => (k : E) * a) :=
        funext (Subgroup.mem_center_iff.mp (hπ.ker_le_center k.property))
      rw [he]
      exact measurePreserving_mul_left μE (k : E)
    have hπt (a : E) : π (t a) = π a := by
      change π (a * (k : E)) = π a
      rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one]
    have hpre : t ⁻¹' (π ⁻¹' C₀) = π ⁻¹' C₀ := by
      ext a
      simp only [mem_preimage, hπt]
    have hmt := ht.restrict_preimage (hπm hC₀)
    rw [hpre] at hmt
    have hcomm : R ∘ o = o ∘ t := by
      funext a
      change qE ((x * a) * (k : E)) = qE (x * (a * (k : E)))
      rw [mul_assoc]
    change MeasurePreserving R (Measure.map o m) (Measure.map o m)
    refine ⟨hR, ?_⟩
    rw [Measure.map_map hR ho, hcomm, ← Measure.map_map ho ht.measurable, hmt.map_eq]
  · intro k
    have hk := measurePreserving_coverAutomorphic_kernelRight hπ hK σ ell S k
    exact ⟨hk.measurable, (Measure.map_smul c hk.measurable.aemeasurable).trans
      (congrArg (c • ·) hk.map_eq)⟩
  · let haarFactor := (coverHaarScalarFactor hπ : ℝ≥0∞)
    have hmap : Measure.map π m = haarFactor • (μA).restrict C₀ := by
      have hμ : MeasurePreserving π μE (haarFactor • μA) := ⟨hπm, map_coverHaarMeasure hπ⟩
      simpa only [Measure.restrict_smul] using (hμ.restrict_preimage hC₀).map_eq
    have horbit : proj ∘ o = o₀ ∘ π := by
      funext a
      change qA (π (x * a)) = qA (π x * π a)
      rw [map_mul]
    change Measure.map proj (Measure.map o m) ≤
      Measure.map proj (c • coverAutomorphicMeasure hK hπ σ ell S)
    rw [Measure.map_map hP ho, horbit, ← Measure.map_map ho₀ hπm, hmap,
      Measure.map_smul haarFactor ho₀.aemeasurable, Measure.map_smul c hP.aemeasurable,
      map_coverAutomorphicMeasure hK hπ hσ ell hell S hS, smul_comm c haarFactor]
    exact smul_le_smul_left haarFactor hdom

/-- Polynomial growth of the kernel convolution is controlled by one
exponent for a fixed weight. The exponent is uniform over compact
kernel supports and compact sets of finite components of the base points. -/
def CoverWeightedPointwiseConvolutionStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  ∀ (n : ℕ) (rho : GroupScheme.MatrixRepresentation G (Fin n)),
  0 < n → GroupScheme.IsClosedSubgroup rho →
  ∀ (ell : RealCharacterDual F P → ℝ), Continuous ell →
  ∀ (W r : ℝ), 0 < W → 0 ≤ r →
  (∀ a : A, Real.exp (ell (hK.height a)) ≤ W * adelicHeight F G rho a ^ r) →
  ∃ R : ℝ, 0 ≤ R ∧ ∀ (Kf : Set (FiniteAdelicGroupPoints F G)), IsCompact Kf →
    ∀ (C : Set E), IsCompact C →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : Set (RealCharacterDual F P)), @MeasurableSet _ (borel _) S →
      ∀ x : E, finite F G (π x) ∈ Kf →
      (∀ a ∈ C, hK.height (π (x * a)) ∈ S) →
      ∀ (f : X → ℂ), Measurable f →
      let I := coverChamberSquareIntegral hK hπ ell S (f ∘ qE)
      I < ∞ → ∀ (h : E → ℂ) (hh : MemLp h 2 ((μE).restrict C)), Function.support h ⊆ C →
        Integrable (fun a => h a * f (qE (x * a))) μE ∧
        ‖coverRightConvolution hπ h (f ∘ qE) x‖ ≤
          B * adelicHeight F G rho (π x) ^ R * ‖hh.toLp h‖ * Real.sqrt I.toReal

include hσ in
theorem coverWeightedPointwiseConvolution :
    CoverWeightedPointwiseConvolutionStatement hK hπ (σ := σ) := by
  classical
  intro n rho hn hrho ell hell W r hW hr hweight
  let H := adelicHeight F G rho
  have hH (a : A) : 0 < H a := zero_lt_one.trans_le (one_le_adelicHeight F G rho hn a)
  obtain ⟨d, hdom⟩ := adelicWeightedSupportMeasure F G n rho hn hrho
    (parabolicPrincipalSubgroup F p) (parabolicPrincipalSubgroup_le F p)
  refine ⟨(d : ℝ) / 2 + r, by positivity, fun Kf hKf C hC => ?_⟩
  have hC₀ : IsCompact (π '' C) := hC.image hπ.isCoveringMap.continuous
  obtain ⟨B, hB, hdomC⟩ := hdom Kf hKf (π '' C) hC₀
  obtain ⟨L₀, hL₀⟩ := (hC₀.image (continuous_adelicHeight F G rho hn)).bddAbove
  let L := max L₀ 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  let M := W * L ^ r
  have hM : 0 < M := mul_pos hW (Real.rpow_pos_of_pos hL _)
  refine ⟨Real.sqrt B * M, mul_nonneg (Real.sqrt_nonneg _) hM.le, ?_⟩
  intro S hS x hx hxs f hf I hI h hh hsub
  let T := domainHeight F p hK ⁻¹' S
  let ν := coverAutomorphicMeasure hK hπ σ ell S
  have hIeq : I = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ) ∂ν :=
    coverChamberSquareIntegral_eq_automorphic hK hπ σ ell S hf
  have hnorm : eLpNorm f 2 ν = I ^ (1 / 2 : ℝ) := by
    rw [hIeq]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
        hf.aestronglyMeasurable
  have hmem : MemLp f 2 ν := by
    rw [memLp_iff, hnorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hI.ne
  have hLp : ‖hmem.toLp f‖ = Real.sqrt I.toReal := by
    rw [Lp.norm_toLp, hnorm, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  let m := M * H (π x) ^ r
  have hm : 0 < m := mul_pos hM (Real.rpow_pos_of_pos (hH _) _)
  let b := m⁻¹ ^ 2
  have hb : 0 < b := pow_pos (inv_pos.mpr hm) _
  let q := LeftCosetSpace.mk (parabolicPrincipalSubgroup F p)
  have hδ (a : A) (ha : a ∈ π '' C) :
      ENNReal.ofReal b ≤ domainDensity F p hK ell (q (π x * a)) := by
    have haL : H a ≤ L := (hL₀ ⟨a, ha, rfl⟩).trans (le_max_left _ _)
    have hxa : H (π x * a) ≤ H (π x) * L :=
      (adelicHeight_mul_le F G rho hn (π x) a).trans
        (mul_le_mul_of_nonneg_left haL (hH _).le)
    have hma : Real.exp (ell (hK.height (π x * a))) ≤ m := calc
      _ ≤ W * H (π x * a) ^ r := hweight _
      _ ≤ W * (H (π x) * L) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH _).le hxa hr) hW.le
      _ = m := by rw [Real.mul_rpow (hH _).le hL.le]; unfold m M; ring
    have he (t : ℝ) : Real.exp (-2 * t) = (Real.exp t)⁻¹ ^ (2 : ℕ) := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    change ENNReal.ofReal b ≤ ENNReal.ofReal (Real.exp (-2 * ell (hK.height (π x * a))))
    rw [he]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (inv_pos.mpr hm).le (inv_le_inv₀ hm (Real.exp_pos _) |>.mpr hma) _)
  have hdomx := hdomC T (domainDensity F p hK ell) (π x) b hb hx (fun a ha => by
    refine ⟨?_, hδ a ha⟩
    obtain ⟨y, hy, rfl⟩ := ha
    change hK.height (π x * π y) ∈ S
    rw [← map_mul]
    exact hxs y hy)
  let c := B * H (π x) ^ d / b
  have hcoeff : 0 ≤ c := div_nonneg (mul_nonneg hB (pow_nonneg (hH _).le _)) hb.le
  have hdomA : Measure.map (fun a : A => qA (π x * a)) ((μA).restrict (π '' C)) ≤
      ENNReal.ofReal c • automorphicMeasure F p hK ell T := by
    let o := fun a : A => q (π x * a)
    have ho : Measurable o := (measurable_mk _).comp (continuous_const_mul (π x)).measurable
    have hmA : Measurable (toAutomorphic F p) := (continuous_toAutomorphic F p).measurable
    change Measure.map (toAutomorphic F p ∘ o) ((μA).restrict (π '' C)) ≤
      ENNReal.ofReal c • Measure.map (toAutomorphic F p) (domainMeasure F p hK ell T)
    rw [← Measure.map_map hmA ho, ← Measure.map_smul _ hmA.aemeasurable]
    exact Measure.map_mono hdomx hmA
  have hdomE := coverSupportMeasure_le_of_base hK hπ hσ ell hell S hS x C hC
    (ENNReal.ofReal c) hdomA
  obtain ⟨hi, hbound⟩ := norm_integral_mul_comp_le_of_map_restrict_le μE ν
    ((measurable_mk σ.range).comp (continuous_const_mul x).measurable)
    hcoeff hdomE hh hsub hmem
  refine ⟨hi, hbound.trans_eq ?_⟩
  have hsqrt : Real.sqrt c = Real.sqrt B * M * H (π x) ^ ((d : ℝ) / 2 + r) := by
    unfold c
    rw [Real.sqrt_div (mul_nonneg hB (pow_nonneg (hH _).le _)), Real.sqrt_mul hB,
      show Real.sqrt b = m⁻¹ from Real.sqrt_sq (inv_pos.mpr hm).le,
      div_inv_eq_mul, Real.sqrt_eq_rpow (x := H (π x) ^ d), ← Real.rpow_natCast (H (π x)) d,
      ← Real.rpow_mul (hH _).le, Real.rpow_add (hH _)]
    rw [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring]
    unfold m
    ring
  rw [hsqrt, hLp]
  ring

end Langlands.Covering.CentralCover
