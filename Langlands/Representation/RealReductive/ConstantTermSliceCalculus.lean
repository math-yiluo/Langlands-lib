import Langlands.Representation.RealReductive.CartanLengthMulComparison
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Representation.RealReductive.ConstantTermXiEstimateStatement
import Langlands.Representation.RealReductive.SphericalXiLogComparison
import Langlands.Representation.RealReductive.SphericalXiReflection
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Differentiation of the nilradical integral

The spherical weight that bounds a Schwartz function changes by at most a constant
under translations by a compact set. Integrability of the weight on the nilradical
therefore gives local domination on the entire zero group, where the ambient integral
can be differentiated before restricting to the Levi slice. -/

noncomputable section

open Filter MeasureTheory Set Topology Langlands.LinearLieGroup Langlands.Geometry.Manifold
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable (d : R.IwasawaCoordinates)

/-- The real weight occurring in Schwartz pointwise estimates. -/
def sphericalDecayWeight (s : ℝ) (g : G) : ℝ :=
  sphericalXi d g * (1 + R.cartanLength g) ^ (-s)

private theorem one_add_cartanLength_pos (g : G) : 0 < 1 + R.cartanLength g :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (R.cartanLength_nonneg g))

theorem sphericalDecayWeight_nonneg (s : ℝ) (g : G) : 0 ≤ sphericalDecayWeight d s g :=
  mul_nonneg (sphericalXi_pos d g).le (Real.rpow_nonneg (one_add_cartanLength_pos (R := R) g).le _)

theorem continuous_sphericalDecayWeight (s : ℝ) : Continuous (sphericalDecayWeight d s) :=
  (continuous_sphericalXi d).mul
    ((continuous_const.add R.continuous_cartanLength_of_traceForm).rpow_const
      fun g => Or.inl (one_add_cartanLength_pos (R := R) g).ne')

theorem sphericalDecayWeight_antitone (g : G) : Antitone (fun s => sphericalDecayWeight d s g) :=
  fun _ _ hab => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (R.cartanLength_nonneg g))
      (neg_le_neg hab)) (sphericalXi_pos d g).le

theorem norm_le_schwartzDerivativeSeminorm
    {F : R.zeroGroup → ℂ} (left right : List R.zeroGroupLieAlgebra)
    {s : ℝ} (h : schwartzDerivativeSeminorm d left right s F ≠ ⊤) (g : R.zeroGroup) :
    ‖R.mixedInvariantDerivative left right F g‖ ≤
      (schwartzDerivativeSeminorm d left right s F).toReal * sphericalDecayWeight d s (g : G) :=
  HarishChandraSchwartz.norm_le_of_nu
    (fun x : R.zeroGroup => sphericalXi_pos d (x : G))
    (fun x : R.zeroGroup => R.cartanLength_nonneg (x : G)) h g

private theorem sphericalXi_mul_le_of_isCompact {C : Set G} (hC : IsCompact C) :
    ∃ B > (0 : ℝ), ∀ h ∈ C, ∀ x : G, sphericalXi d (x * h) ≤ B * sphericalXi d x := by
  have hproj : Continuous (fun p : R.maximalCompact × G => d.rho (d.projection ((p.1 : G) * p.2))) :=
    (d.rho.continuous_of_finiteDimensional.comp d.continuous_projection).comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  obtain ⟨B, hB⟩ := (isCompact_univ.prod hC).exists_bound_of_continuousOn hproj.continuousOn
  refine ⟨Real.exp B, Real.exp_pos _, fun h hh x => ?_⟩
  have hlog : Real.log (sphericalXi d (x * h)) - Real.log (sphericalXi d x) ≤ B :=
    (le_abs_self _).trans ((d.abs_log_sphericalXi_mul_sub_le x h).trans
      (ciSup_le fun k => by simpa only [Real.norm_eq_abs] using hB (k, h) ⟨mem_univ k, hh⟩))
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hlog)
  rwa [Real.exp_add, Real.exp_log (sphericalXi_pos d _), Real.exp_log (sphericalXi_pos d _)] at he

theorem exists_sphericalDecayWeight_mul_le {s : ℝ} (hs : 0 ≤ s)
    {C : Set G} (hC : IsCompact C) :
    ∃ B > (0 : ℝ), ∀ h ∈ C, ∀ x : G,
      sphericalDecayWeight d s (x * h) ≤ B * sphericalDecayWeight d s x := by
  obtain ⟨A, hA, hXi⟩ := sphericalXi_mul_le_of_isCompact d hC
  have hσ : Continuous (fun g : G => 1 + R.cartanLength g) :=
    continuous_const.add R.continuous_cartanLength_of_traceForm
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hσ.continuousOn
  obtain ⟨L, hL, hLbound⟩ := R.exists_one_add_cartanLength_le_mul
  let D := L * max 1 B
  have hD : 0 < D := mul_pos hL (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨A * D ^ s, mul_pos hA (Real.rpow_pos_of_pos hD _), fun h hh x => ?_⟩
  have hhB : 1 + R.cartanLength h ≤ max 1 B := by
    have hb := hB h hh
    rw [Real.norm_of_nonneg (one_add_cartanLength_pos h).le] at hb
    exact hb.trans (le_max_right _ _)
  have hle : (1 + R.cartanLength x) / D ≤ 1 + R.cartanLength (x * h) := by
    apply (div_le_iff₀ hD).mpr
    calc
      1 + R.cartanLength x ≤ L * ((1 + R.cartanLength (x * h)) * (1 + R.cartanLength h)) :=
        hLbound x h
      _ ≤ L * ((1 + R.cartanLength (x * h)) * max 1 B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhB (one_add_cartanLength_pos (x * h)).le) hL.le
      _ = (1 + R.cartanLength (x * h)) * D := by dsimp [D]; ring
  have hpow : (1 + R.cartanLength (x * h)) ^ (-s) ≤ D ^ s * (1 + R.cartanLength x) ^ (-s) := by
    refine (Real.rpow_le_rpow_of_nonpos (div_pos (one_add_cartanLength_pos x) hD) hle
      (neg_nonpos.mpr hs)).trans_eq ?_
    rw [Real.div_rpow (one_add_cartanLength_pos x).le hD.le, div_eq_mul_inv,
      Real.rpow_neg hD.le, inv_inv, mul_comm]
  unfold sphericalDecayWeight
  calc
    _ ≤ (A * sphericalXi d x) * (D ^ s * (1 + R.cartanLength x) ^ (-s)) :=
      mul_le_mul (hXi h hh x) hpow
        (Real.rpow_nonneg (one_add_cartanLength_pos (x * h)).le _) (mul_nonneg hA.le (sphericalXi_pos d x).le)
    _ = _ := by ring

theorem exists_sphericalDecayWeight_mul_left_le {s : ℝ} (hs : 0 ≤ s)
    {C : Set G} (hC : IsCompact C) :
    ∃ B > (0 : ℝ), ∀ h ∈ C, ∀ x : G,
      sphericalDecayWeight d s (h * x) ≤ B * sphericalDecayWeight d s x := by
  obtain ⟨B, hB, h⟩ := exists_sphericalDecayWeight_mul_le d hs (hC.image continuous_inv)
  refine ⟨B, hB, fun z hz x => ?_⟩
  have hzx := h z⁻¹ ⟨z, hz, rfl⟩ x⁻¹
  simpa only [← mul_inv_rev, sphericalDecayWeight, sphericalXi_inv d, R.cartanLength_inv] using hzx

end RealReductiveGroup

namespace ParabolicPair

open RealReductiveGroup

open private zeroToUnits zeroExpStructure zeroRangeEquiv contMDiff_comp_zeroRangeEquiv_symm
  from Langlands.Representation.RealReductive.Schwartz

variable (P : ParabolicPair R)
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μN : Measure P.nilradicalSubgroup)

/-- The unnormalized nilradical integral, with its argument in the ambient zero group. -/
def nilradicalIntegral (F : R.zeroGroup → ℂ) (x : R.zeroGroup) : ℂ :=
  ∫ n : P.nilradicalSubgroup, F (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x) ∂μN

theorem exists_integrable_sphericalDecayWeight (hXi : ConstantTermXiEstimateStatement.{u, v})
    (d : R.IwasawaCoordinates) (dL : P.leviGroup.IwasawaCoordinates) [μN.IsHaarMeasure] :
    ∃ s : ℝ, 0 ≤ s ∧ Integrable (fun n : P.nilradicalSubgroup =>
      sphericalDecayWeight d s (n : G)) μN := by
  obtain ⟨s, _, h⟩ := hXi 𝔸 G R P d dL μN 0 le_rfl
  have he : (((P.splitZeroExp 0 : R.zeroGroup)) : G) = 1 :=
    congrArg (fun z : P.leviSubgroup => (z : G)) (P.splitPartExp_zero)
  have hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN := by
    simpa only [Subgroup.coe_one, he, mul_one, sphericalDecayWeight] using (h 1 0).1
  refine ⟨max s 0, le_max_right _ _, hN.mono'
    (((continuous_sphericalDecayWeight d _).comp continuous_subtype_val).aestronglyMeasurable)
      (ae_of_all _ fun n => ?_)⟩
  rw [Real.norm_of_nonneg (sphericalDecayWeight_nonneg d _ _)]
  exact sphericalDecayWeight_antitone d (n : G) (le_max_left _ _)

omit [BorelSpace P.nilradicalSubgroup] in
/-- Integrability on `N` supplies a common majorant on each compact set of right translates. -/
theorem exists_nilradicalIntegral_bound (d : R.IwasawaCoordinates) {s : ℝ} (hs : 0 ≤ s)
    (hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN)
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (left right : List R.zeroGroupLieAlgebra)
    {C : Set G} (hC : IsCompact C) :
    ∃ B : P.nilradicalSubgroup → ℝ, Integrable B μN ∧
      ∀ n (z : R.zeroGroup), (z : G) ∈ C →
        ‖R.mixedInvariantDerivative left right F
          (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * z)‖ ≤ B n := by
  obtain ⟨A, hA, hweight⟩ := exists_sphericalDecayWeight_mul_le d hs hC
  let ν := (schwartzDerivativeSeminorm d left right s F).toReal
  refine ⟨fun n => (ν * A) * sphericalDecayWeight d s (n : G), hN.const_mul _, fun n z hz => ?_⟩
  exact (norm_le_schwartzDerivativeSeminorm d left right (hF.2 left right s hs).ne _).trans
    (by simpa only [← mul_assoc, Subgroup.coe_mul, Subgroup.coe_inclusion] using
      mul_le_mul_of_nonneg_left (hweight z hz n) ENNReal.toReal_nonneg)

theorem integrable_sphericalDecayWeight_nilradical_mul (d : R.IwasawaCoordinates) {s : ℝ} (hs : 0 ≤ s)
    (hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN)
    (x : G) : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s ((n : G) * x)) μN := by
  obtain ⟨A, _, hA⟩ := exists_sphericalDecayWeight_mul_le d hs (isCompact_singleton (x := x))
  refine (hN.const_mul A).mono'
    (((continuous_sphericalDecayWeight d s).comp (continuous_subtype_val.mul_const x)).aestronglyMeasurable)
      (ae_of_all _ fun n => ?_)
  rw [Real.norm_of_nonneg (sphericalDecayWeight_nonneg d _ _)]
  exact hA x (mem_singleton x) n

theorem integrable_nilradicalTranslate (d : R.IwasawaCoordinates) {s : ℝ} (hs : 0 ≤ s)
    (hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN)
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (x : R.zeroGroup) :
    Integrable (fun n : P.nilradicalSubgroup =>
      F (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x)) μN := by
  let ν := (schwartzDerivativeSeminorm d [] [] s F).toReal
  have hw := P.integrable_sphericalDecayWeight_nilradical_mul μN d hs hN (x : G)
  refine (hw.const_mul ν).mono'
    (((hF.1.continuous R).comp ((continuous_subtype_val.subtype_mk _).mul_const x)).aestronglyMeasurable)
      (ae_of_all _ fun n => ?_)
  simpa only [Subgroup.coe_mul, Subgroup.coe_inclusion, mixedInvariantDerivative, List.foldr_nil] using
    norm_le_schwartzDerivativeSeminorm d [] [] (hF.2 [] [] s hs).ne
      (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x)

/-- Every mixed derivative of a Schwartz function has a smooth unnormalized nilradical
integral, and left invariant differentiation commutes with that integral. -/
theorem nilradicalIntegral_smooth_leftInvariantDerivative
    (d : R.IwasawaCoordinates) {s : ℝ} (hs : 0 ≤ s)
    (hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN)
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F)
    (left right : List R.zeroGroupLieAlgebra) :
    R.IsSmoothOnZeroGroup (P.nilradicalIntegral μN (R.mixedInvariantDerivative left right F)) ∧
    ∀ X : R.zeroGroupLieAlgebra,
      R.leftInvariantDerivative X (P.nilradicalIntegral μN (R.mixedInvariantDerivative left right F)) =
        P.nilradicalIntegral μN (R.mixedInvariantDerivative (X :: left) right F) := by
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  let e := zeroRangeEquiv R
  let i := Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup
  let A := List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra
  let step (X : R.zeroGroupLieAlgebra) (a : A) : A := (X :: a.1, a.2)
  let f (a : A) (n : P.nilradicalSubgroup) (z : (zeroToUnits R).range) :=
    R.mixedInvariantDerivative a.1 a.2 F (i n * e.symm z)
  have hcomp (a : A) (n : P.nilradicalSubgroup) :
      f a n ∘ e = fun x => R.mixedInvariantDerivative a.1 a.2 F (i n * x) := by
    funext x
    simp [f]
  have hsm (a : A) (n : P.nilradicalSubgroup) :
      ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ) ∞ (f a n) := by
    have hf := contMDiff_comp_zeroRangeEquiv_symm R (hF.1.mixedInvariantDerivative R a.1 a.2)
    have hin : ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
        (fun z : (zeroToUnits R).range => e (i n) * z) := contMDiff_const.mul contMDiff_id
    simpa [f, e, Function.comp_def] using hf.comp hin
  have hder (a : A) (n : P.nilradicalSubgroup) (X : R.zeroGroupLieAlgebra) :
      groupDirectionalValue 𝓘(ℝ, R.zeroGroupLieAlgebra) X (f a n) = f (step X a) n := by
    funext z
    have h := groupDirectionalValue_range R (hsm a n) X (e.symm z)
    rw [ContinuousMulEquiv.apply_symm_apply, hcomp] at h
    rw [h]
    simp only [f, step, mixedInvariantDerivative, List.foldr_cons, leftInvariantDerivative, mul_assoc]
  have hmeas (a : A) (z : (zeroToUnits R).range) :
      AEStronglyMeasurable (fun n => f a n z) μN :=
    ((hF.1.mixedInvariantDerivative R a.1 a.2).continuous R |>.comp
      ((continuous_subtype_val.subtype_mk _).mul_const (e.symm z))).aestronglyMeasurable
  have hdom (a : A) (z₀ : (zeroToUnits R).range) :
      ∃ U ∈ 𝓝 z₀, ∃ B : P.nilradicalSubgroup → ℝ, Integrable B μN ∧
        ∀ n z, z ∈ U → ‖f a n z‖ ≤ B n := by
    have := (zeroExpStructure R).locallyCompactSpace
    obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds z₀
    let c (z : (zeroToUnits R).range) : G := (e.symm z : R.zeroGroup)
    have hc : Continuous c := continuous_subtype_val.comp e.symm.continuous
    obtain ⟨B, hB, hbound⟩ := P.exists_nilradicalIntegral_bound μN d hs hN hF a.1 a.2 (hUc.image hc)
    exact ⟨U, hU, B, hB, fun n z hz => hbound n (e.symm z) ⟨z, hz, rfl⟩⟩
  obtain ⟨hI, hD⟩ := contMDiff_integral_of_dominated_invariantDerivatives step hsm hder hmeas hdom
  have he (a : A) :
      P.nilradicalIntegral μN (R.mixedInvariantDerivative a.1 a.2 F) =
        (fun z => ∫ n, f a n z ∂μN) ∘ e := by
    funext x
    simp [nilradicalIntegral, f, i]
  refine ⟨?_, fun X => ?_⟩
  · rw [he (left, right)]
    exact isSmoothOnZeroGroup_of_contMDiff_range R (hI (left, right))
  · rw [he (left, right), he (X :: left, right)]
    funext x
    rw [← groupDirectionalValue_range R (hI (left, right)) X x, hD (left, right) X]
    rfl

private theorem hasDerivAt_zeroGroupExp_smul_mul {F : R.zeroGroup → ℂ}
    (hF : R.IsSmoothOnZeroGroup F) (X : R.zeroGroupLieAlgebra) (x : R.zeroGroup) (t : ℝ) :
    HasDerivAt (fun a : ℝ => F (R.zeroGroupExp (a • X) * x))
      (R.rightInvariantDerivative X F (R.zeroGroupExp (t • X) * x)) t := by
  let e := zeroRangeEquiv R
  let h := zeroExpStructure R
  let := h.chartedSpace
  let := h.lieGroup ∞
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
      (fun a : ℝ => h.expG (a • X) * e x) :=
    (h.contMDiff_expG_comp (contDiff_id.smul contDiff_const)).mul contMDiff_const
  have hc : ContDiff ℝ ∞ (fun a : ℝ => F (R.zeroGroupExp (a • X) * x)) := by
    simpa [Function.comp_def, e, zeroGroupExp] using
      ((contMDiff_comp_zeroRangeEquiv_symm R hF).comp hg).contDiff
  apply ((hc.differentiable (by simp)) t).hasDerivAt.congr_deriv
  unfold rightInvariantDerivative
  rw [← show (0 : ℝ) + t = t by simp, ← deriv_comp_add_const]
  congr 1
  funext a
  simp only [zero_add]
  simp only [zeroGroupExp, (zeroExpStructure R).expG_add_smul, map_mul, mul_assoc]

/-- Differentiate a left translation of the integrand before integrating over the nilradical. -/
theorem hasDerivAt_integral_zeroGroupExp_mul (d : R.IwasawaCoordinates) {s : ℝ} (hs : 0 ≤ s)
    (hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN)
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (X : R.zeroGroupLieAlgebra) (x : R.zeroGroup) :
    HasDerivAt (fun t : ℝ => ∫ n : P.nilradicalSubgroup,
      F (R.zeroGroupExp (t • X) * (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x)) ∂μN)
      (P.nilradicalIntegral μN (R.rightInvariantDerivative X F) x) 0 := by
  let := (zeroExpStructure R).chartedSpace
  let i := Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup
  let curve (t : ℝ) := R.zeroGroupExp (t • X)
  let f (t : ℝ) (n : P.nilradicalSubgroup) := F (curve t * (i n * x))
  let f' (t : ℝ) (n : P.nilradicalSubgroup) := R.rightInvariantDerivative X F (curve t * (i n * x))
  have hcurve : Continuous curve :=
    (zeroRangeEquiv R).symm.continuous.comp
      ((zeroExpStructure R).contMDiff_expG.continuous.comp (continuous_id.smul continuous_const))
  have hcont (t : ℝ) : Continuous (fun n : P.nilradicalSubgroup => curve t * (i n * x)) :=
    continuous_const.mul ((continuous_subtype_val.subtype_mk _).mul_const x)
  have hz : curve 0 = 1 := by simp [curve, zeroGroupExp]
  have hweight := P.integrable_sphericalDecayWeight_nilradical_mul μN d hs hN (x : G)
  obtain ⟨A, _, hbound⟩ := exists_sphericalDecayWeight_mul_left_le d hs
    (isCompact_Icc.image (continuous_subtype_val.comp hcurve) :
      IsCompact ((fun t : ℝ => (curve t : G)) '' Icc (-1) 1))
  have hint : Integrable (f 0) μN := by
    simpa only [f, hz, one_mul, i] using P.integrable_nilradicalTranslate μN d hs hN hF x
  let ν' := (schwartzDerivativeSeminorm d [] [X] s F).toReal
  have hdom (n : P.nilradicalSubgroup) (t : ℝ) (ht : t ∈ Icc (-1) 1) :
      ‖f' t n‖ ≤ (ν' * A) * sphericalDecayWeight d s ((n : G) * (x : G)) := by
    apply (norm_le_schwartzDerivativeSeminorm d [] [X] (hF.2 [] [X] s hs).ne _).trans
    simpa only [← mul_assoc, i, Subgroup.coe_mul, Subgroup.coe_inclusion] using
      mul_le_mul_of_nonneg_left (hbound (curve t : G) ⟨t, ht, rfl⟩ ((n : G) * (x : G)))
        (ENNReal.toReal_nonneg : 0 ≤ ν')
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μN) (F := f) (F' := f') (x₀ := 0)
    (s := Icc (-1) 1) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => ((hF.1.continuous R).comp (hcont t)).aestronglyMeasurable)
    hint (((hF.1.rightInvariantDerivative R X).continuous R).comp (hcont 0)).aestronglyMeasurable
    (ae_of_all _ hdom)
    (hweight.const_mul (ν' * A))
    (ae_of_all _ fun n t _ => hasDerivAt_zeroGroupExp_smul_mul hF.1 X (i n * x) t)
  simpa only [f, f', hz, one_mul, i, nilradicalIntegral] using hderiv.2

end ParabolicPair

end Langlands.RealReductive
