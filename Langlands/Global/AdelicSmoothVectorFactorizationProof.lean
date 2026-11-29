import Langlands.Global.AdelicSmoothVectorFactorizationStatement
import Langlands.Representation.Archimedean.SmoothVectorFactorizationProof
import Langlands.Analysis.DixmierMalliavin.Product
import Langlands.Global.AdelicGroupPolish

/-! # Smooth-vector factorization for the original adelic group Haar action

The theorem `adelicSmoothVectorFactorization` proves
`AdelicSmoothVectorFactorizationStatement`: the archimedean Dixmier–Malliavin factorization
`Langlands.Archimedean.smoothVectorFactorization` on `G(F_∞)` is tensored with the normalized
indicator of a compact open subgroup of the given finite level, transported to `G(𝔸_F)` by
`AdelicGroupPoints.split`, and corrected by the scalar comparing the product Haar measure with
`Measure.haar` on `G(𝔸_F)` (Getz–Hahn, Theorem 4.2.8 and Corollary 9.6.5). -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold ContDiff NNReal ENNReal CompactlySupported
  Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Archimedean AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.DixmierMalliavin

universe u uE

/-- A vector of a jointly continuous Banach representation of `G(𝔸_F)` that is smooth at
infinity and fixed by an open subgroup `L` of `G(𝔸_F^∞)` is a finite sum of averages
`∫ k_i(g) • π(g) w_i dg` against adelic test functions, with `w_i` smooth at infinity.
The proof applies the archimedean factorization and inserts the normalized indicator of
`L ∩ FiniteAdelicGroupPoints.compactOpenSubgroup F G`. -/
theorem adelicSmoothVectorFactorization : AdelicSmoothVectorFactorizationStatement.{u, uE} := by
  intro F _ _ G _ _ hG
  dsimp only
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := reductiveChartedSpace F G hG
  intro E _ _ _ π hπ L v hv hL
  classical
  let A := AdelicGroupPoints F G
  let Ai := InfiniteAdelicGroupPoints F G
  let Af := FiniteAdelicGroupPoints F G
  let : MeasurableSpace Ai := borel Ai
  have : BorelSpace Ai := ⟨rfl⟩
  let : MeasurableSpace Af := borel Af
  have : BorelSpace Af := ⟨rfl⟩
  let ν : Measure A := Measure.haar
  let νi : Measure Ai := Measure.haar
  let νf : Measure Af := Measure.haar
  let πi := π.comp (ofInfinite F G).toMonoidHom
  have hπi : IsContinuousRepresentation πi :=
    hπ.comp (((ofInfinite F G).continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨N, j, hj⟩ := exists_isClosedLinearRealization F G hG
  obtain ⟨n, w, k, hk, hvsum⟩ := smoothVectorFactorization _ Ai _ j hj νi E πi hπi
    univ Filter.univ_mem v hv
  let U := L.toSubgroup ⊓ (FiniteAdelicGroupPoints.compactOpenSubgroup F G).toSubgroup
  have hUo : IsOpen (U : Set Af) :=
    L.isOpen.inter (FiniteAdelicGroupPoints.compactOpenSubgroup F G).isOpen
  have hUc : IsCompact (U : Set Af) :=
    (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G).of_isClosed_subset
      (U.isClosed_of_isOpen hUo) inter_subset_right
  let m : ℝ := νf.real U
  have hm : 0 < m := ENNReal.toReal_pos
    (hUo.measure_ne_zero νf ⟨1, U.one_mem⟩) hUc.measure_lt_top.ne
  let χ : Af → ℂ := fun b => ((m⁻¹ : ℝ) : ℂ) * cosetIndicator U 1 b
  have hχc : Continuous χ := continuous_const.mul (continuous_cosetIndicator U hUo 1)
  have hχs : HasCompactSupport χ := (hasCompactSupport_cosetIndicator U hUc 1).mul_left
  have hχval (b : Af) : χ b = (U : Set Af).indicator (fun _ => ((m⁻¹ : ℝ) : ℂ)) b := by
    simp [χ, cosetIndicator_apply, Set.indicator, mul_ite]
  have hχint : ∫ b, χ b ∂νf = 1 := by
    simp_rw [hχval]
    rw [integral_indicator_const _ hUo.measurableSet]
    change m • ((m⁻¹ : ℝ) : ℂ) = 1
    rw [Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hm.ne', Complex.ofReal_one]
  let e := split F G
  let ν' : Measure A := (νi.prod νf).map e.symm
  have : ν'.IsHaarMeasure := e.symm.isHaarMeasure_map _
  let c := Measure.haarScalarFactor ν' ν
  have hν' : ν' = (c : ℝ≥0∞) • ν := Measure.isMulLeftInvariant_eq_smul ν' ν
  let K (i : Fin n) : C_c(Ai × Af, ℂ) :=
    tensorCc (k i) χ (hk i).2.1.continuous hχc (hk i).2.2.1 hχs
  let f (i : Fin n) (g : A) := (c : ℂ) * K i (e g)
  have hfc (i : Fin n) : Continuous (f i) :=
    continuous_const.mul ((K i).continuous.comp e.continuous)
  have hfcs (i : Fin n) : HasCompactSupport (f i) :=
    ((K i).hasCompactSupport.comp_homeomorph e.toHomeomorph).mul_left
  have htest (i : Fin n) : IsAdelicTestFunction F G (f i) := by
    refine ⟨⟨hfc i, fun b => ?_, U, hUo, fun l hl g => ?_⟩,
      hfcs i, U, hUo, fun l hl g => ?_⟩
    · apply (reductive_isPlotSmooth_iff_contMDiff F G hG _).2
      have he : functionInfiniteSlice F G (f i) b = fun a => (c : ℂ) * (k i a * χ b) := by
        funext a
        change (c : ℂ) * K i (e (e.symm (a, b))) = _
        rw [e.apply_symm_apply]
        rfl
      rw [he]
      exact contMDiff_const_mul (contMDiff_mul_const (hk i).2.1 _) _
    · have hs : e (ofFinite F G l) = (1, l) := by simp [e]
      change (c : ℂ) * K i (e (g * ofFinite F G l)) = _
      rw [map_mul, hs]
      change (c : ℂ) * (k i ((e g).1 * 1) * χ ((e g).2 * l)) =
        (c : ℂ) * (k i (e g).1 * χ (e g).2)
      rw [mul_one]
      simp only [χ, cosetIndicator_mul U 1 (e g).2 hl]
    · have hs : e (ofFinite F G l) = (1, l) := by simp [e]
      change (c : ℂ) * K i (e (ofFinite F G l * g)) = _
      rw [map_mul, hs]
      change (c : ℂ) * (k i (1 * (e g).1) * χ (l * (e g).2)) =
        (c : ℂ) * (k i (e g).1 * χ (e g).2)
      rw [one_mul]
      have hl' : (1 : Af)⁻¹ * l * 1 ∈ U := by simpa using hl
      simp only [χ, cosetIndicator_mul_left U 1 (e g).2 hl']
  let W (i : Fin n) : E := ∫ a, k i a • πi a (w i) ∂νi
  have hFiniteIntegrable (x : E) : Integrable (fun b => χ b • π (ofFinite F G b) x) νf := by
    have hx := hπ.comp ((ofFinite F G).continuous.prodMk (continuous_const (y := x)))
    exact (hχc.smul hx).integrable_of_hasCompactSupport hχs.smul_right
  have hInt (i : Fin n) : Integrable (fun g => f i g • π g (w i)) ν :=
    ((hfc i).smul (hπ.comp (continuous_id.prodMk continuous_const)))
      |>.integrable_of_hasCompactSupport (hfcs i).smul_right
  refine ⟨n, w, f, fun i => ⟨(hk i).1, htest i,
    (hfc i).integrable_of_hasCompactSupport (hfcs i), hInt i⟩, ?_⟩
  have hIntEq (i : Fin n) :
      (∫ g, f i g • π g (w i) ∂ν) = ∫ b, χ b • π (ofFinite F G b) (W i) ∂νf := by
    let B (p : Ai × Af) : E := K i p • π (e.symm p) (w i)
    have hB : Integrable B (νi.prod νf) :=
      ((K i).continuous.smul (hπ.comp (e.symm.continuous.prodMk continuous_const)))
        |>.integrable_of_hasCompactSupport (K i).hasCompactSupport.smul_right
    calc
      _ = ∫ g, K i (e g) • π g (w i) ∂ν' := by
        rw [hν', integral_smul_measure]
        change (∫ g, ((c : ℂ) * K i (e g)) • π g (w i) ∂ν) =
          (c : ℝ) • ∫ g, K i (e g) • π g (w i) ∂ν
        simp_rw [mul_smul, integral_smul]
        rfl
      _ = ∫ p, B p ∂(νi.prod νf) := by
        change (∫ g, K i (e g) • π g (w i) ∂((νi.prod νf).map
          e.symm.toHomeomorph.toMeasurableEquiv)) = _
        rw [integral_map_equiv]
        apply integral_congr_ae
        exact ae_of_all _ fun p => by
          change K i (e (e.symm p)) • π (e.symm p) (w i) = B p
          rw [e.apply_symm_apply]
      _ = _ := by
        rw [integral_prod_symm _ hB]
        apply integral_congr_ae
        exact ae_of_all _ fun b => by
          change (∫ a, B (a, b) ∂νi) =
            χ b • π (ofFinite F G b) (∫ a, k i a • πi a (w i) ∂νi)
          rw [← (π (ofFinite F G b)).integral_comp_comm (hk i).2.2.2.2, ← integral_smul]
          apply integral_congr_ae
          exact ae_of_all _ fun a => by
            have hp : e.symm (a, b) = ofFinite F G b * ofInfinite F G a := by
              simp [e, pair, ← map_mul]
            change (k i a * χ b) • π (e.symm (a, b)) (w i) =
              χ b • π (ofFinite F G b) (k i a • πi a (w i))
            rw [hp, map_mul, mul_apply_eq_comp, map_smul, ← mul_smul, mul_comm]
            rfl
  have hFix : (∫ b, χ b • π (ofFinite F G b) v ∂νf) = v := by
    have he (b : Af) : χ b • π (ofFinite F G b) v = χ b • v := by
      by_cases hb : b ∈ U
      · exact congrArg (χ b • ·) (hL ⟨b, hb.1⟩)
      · have hzero : χ b = 0 := (hχval b).trans (Set.indicator_of_notMem hb _)
        simp only [hzero, zero_smul]
    simp_rw [he]
    rw [integral_smul_const, hχint, one_smul]
  change v = ∑ i, ∫ g, f i g • π g (w i) ∂ν
  simp_rw [hIntEq]
  calc
    v = ∫ b, χ b • π (ofFinite F G b) v ∂νf := hFix.symm
    _ = ∫ b, ∑ i, χ b • π (ofFinite F G b) (W i) ∂νf := by
      apply integral_congr_ae
      exact ae_of_all _ fun b => by
        change χ b • π (ofFinite F G b) v = _
        rw [show v = ∑ i, W i from hvsum, map_sum, Finset.smul_sum]
    _ = _ := integral_finsetSum _ fun i _ => hFiniteIntegrable (W i)

end Langlands.Global
