import Langlands.Endoscopy.Weighted.LeviDescent

/-! # Proof of the Levi descent of weighted Lie integrals

Both weighted integrals of unit tests are real parts of lower integrals of
nonnegative functions. The quotient Iwasawa formula, the `K`-invariance of the
set, the unipotent change of variables and the splitting of the set along the
unipotent Lie algebra compute the ambient lower integral as the discriminant
quotient times the Levi lower integral; the discriminant prefactors of
`weightedLieIntegral` then cancel this quotient.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration ActionOrbital MulAction
open scoped ENNReal

section Helpers

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- The orbit function of a unit test is the complexification of a real indicator. -/
theorem orbitFunction_unitTest_eq (x : X) (S : Set X) (q : LeftQuotient (stabilizer G x)) :
    orbitFunction G x (unitTest S) q =
      ((orbitFunction G x (S.indicator fun _ => (1 : ℝ)) q : ℝ) : ℂ) := by
  induction q using Quotient.inductionOn with
  | h g =>
    change unitTest S (g⁻¹ • x) = ((S.indicator (fun _ => (1 : ℝ)) (g⁻¹ • x) : ℝ) : ℂ)
    by_cases h : g⁻¹ • x ∈ S <;> simp [unitTest, h]

/-- The orbit function of the real indicator of a set is nonnegative. -/
theorem orbitFunction_indicator_nonneg (x : X) (S : Set X) (q : LeftQuotient (stabilizer G x)) :
    0 ≤ orbitFunction G x (S.indicator fun _ => (1 : ℝ)) q := by
  induction q using Quotient.inductionOn with
  | h g => exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Measurability of the orbit function of a unit test gives measurability of the orbit
function of the real indicator, its real part. -/
theorem measurable_orbitFunction_indicator (x : X) (S : Set X)
    [MeasurableSpace (LeftQuotient (stabilizer G x))]
    (h : Measurable (orbitFunction G x (unitTest S))) :
    Measurable (orbitFunction G x (S.indicator fun _ => (1 : ℝ))) := by
  have hre : orbitFunction G x (S.indicator fun _ => (1 : ℝ)) =
      fun q => (orbitFunction G x (unitTest S) q).re := by
    funext q
    rw [orbitFunction_unitTest_eq]
    simp
  rw [hre]
  exact Complex.measurable_re.comp h

/-- A weighted unit-test integral as the real part of a lower integral. -/
theorem arthurIntegral_unitTest_eq {Q : Type*} [MeasurableSpace Q] (ν : Measure Q)
    {I : Type*} [Finite I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (Y : Q → I → V) (r : Q → ℝ)
    (hY : Measurable fun q => arthurWeight μ (Y q)) (hr : Measurable r) (hr0 : ∀ q, 0 ≤ r q) :
    arthurIntegral ν μ Y (fun q => (r q : ℂ)) =
      (((∫⁻ q, ENNReal.ofReal (arthurWeight μ (Y q) * r q) ∂ν).toReal : ℝ) : ℂ) := by
  have key : ∀ q, arthurIntegrand μ Y (fun q => (r q : ℂ)) q =
      ((arthurWeight μ (Y q) * r q : ℝ) : ℂ) := fun q => by
    simp [arthurIntegrand]
  have hw0 : ∀ q, 0 ≤ arthurWeight μ (Y q) := fun q => measureReal_nonneg
  rw [arthurIntegral, integral_congr_ae (Filter.Eventually.of_forall key), integral_complex_ofReal,
    integral_eq_lintegral_of_nonneg_ae (f := fun q => arthurWeight μ (Y q) * r q)
      (Filter.Eventually.of_forall fun q => mul_nonneg (hw0 q) (hr0 q))
      (hY.mul hr).aestronglyMeasurable]

end Helpers

universe u v w z y i j k l

/-- The weighted Lie integral of the unit test of `𝔨` at `e x` equals the weighted Lie
integral on the Levi of the unit test of `e ⁻¹' 𝔨` at `x` (Waldspurger 2009, §4.4). -/
theorem leviDescent : LeviDescentStatement.{u, v, w, z, y, i, j, k, l} := by
  intro F _ _ _ _ 𝔤 _ _ _ _ _ 𝔩 _ _ _ e G _ _ M _ _ f he x hD _ _ ν νM U K _ _ du dk _ hIw
    n dn lat hlat hK hsplit hvol hC I _ V _ _ _ _ _ μ _ IM _ VM _ _ _ _ _ μM _ Y YM hY
    hwY hwYM hf hfM
  set rG := orbitFunction G (e x) (lat.indicator fun _ => (1 : ℝ)) with hrG_def
  set rM := orbitFunction M x ((e ⁻¹' lat).indicator fun _ => (1 : ℝ)) with hrM_def
  have hrG : Measurable rG := measurable_orbitFunction_indicator _ _ hf
  have hrM : Measurable rM := measurable_orbitFunction_indicator _ _ hfM
  set c0 : ℝ := lieDiscriminantFactor F x / lieDiscriminantFactor F (e x) with hc0_def
  have hfH := stabilizer_map_le f e he x
  have hmain : ∫⁻ q, ENNReal.ofReal (arthurWeight μ (Y q) * rG q) ∂ν =
      ENNReal.ofReal c0 * ∫⁻ p, ENNReal.ofReal (arthurWeight μM (YM p) * rM p) ∂νM := by
    rw [hIw (fun q => ENNReal.ofReal (arthurWeight μ (Y q) * rG q))
        (ENNReal.measurable_ofReal.comp (hwY.mul hrG)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    induction p using Quotient.inductionOn with
    | h m =>
    obtain ⟨Z, hZdef⟩ : ∃ Z, Z = e (m⁻¹ • x) := ⟨_, rfl⟩
    have hsplitZ : ∀ N ∈ n, Z + N ∈ lat ↔ Z ∈ lat ∧ N ∈ lat := by
      rw [hZdef]; exact hsplit _
    have hsub : ∀ w : 𝔤, Z + (w - Z) = w := fun w => by abel
    set wM := arthurWeight μM (YM (Quotient.mk _ m))
    have hZ : ∀ (t : U) (c : K),
        rG (leviCoset f _ _ hfH ((t : G) * c) (Quotient.mk _ m)) =
          lat.indicator (fun _ => (1 : ℝ)) ((t : G)⁻¹ • Z) := by
      intro t c
      rw [leviCoset_mk]
      change lat.indicator (fun _ => (1 : ℝ)) ((f m * ((t : G) * c))⁻¹ • e x) = _
      have h1 : (f m * ((t : G) * c))⁻¹ • e x = (c : G)⁻¹ • ((t : G)⁻¹ • Z) := by
        rw [hZdef, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, ← map_inv f m, he]
      rw [h1]
      by_cases hmem : (t : G)⁻¹ • Z ∈ lat
      · have hc : (c : G)⁻¹ • ((t : G)⁻¹ • Z) ∈ lat := (hK _ (K.inv_mem c.2) _).2 hmem
        rw [Set.indicator_of_mem hc, Set.indicator_of_mem hmem]
      · have hc : (c : G)⁻¹ • ((t : G)⁻¹ • Z) ∉ lat := fun h =>
          hmem ((hK _ (K.inv_mem c.2) _).1 h)
        rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hmem]
    have hrMm : rM (Quotient.mk _ m) = lat.indicator (fun _ => (1 : ℝ)) Z := by
      rw [hZdef]
      change (e ⁻¹' lat).indicator (fun _ => (1 : ℝ)) (m⁻¹ • x) = _
      by_cases hmem : e (m⁻¹ • x) ∈ lat
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show m⁻¹ • x ∈ e ⁻¹' lat from hmem)]
      · rw [Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (show m⁻¹ • x ∉ e ⁻¹' lat from hmem)]
    have hφ : Measurable fun y : 𝔤 =>
        ENNReal.ofReal (wM * lat.indicator (fun _ => (1 : ℝ)) (Z + y)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_const.indicator hlat).comp (measurable_const_add Z)))
    have hCm := hC m _ hφ
    rw [← hZdef] at hCm
    simp only [hsub] at hCm
    calc ∫⁻ t, ∫⁻ c, ENNReal.ofReal (arthurWeight μ (Y (leviCoset f _ _ hfH ((t : G) * c)
            (Quotient.mk _ m))) * rG (leviCoset f _ _ hfH ((t : G) * c) (Quotient.mk _ m))) ∂dk ∂du
        = ∫⁻ t, ENNReal.ofReal (wM * lat.indicator (fun _ => (1 : ℝ)) ((t : G)⁻¹ • Z)) ∂du := by
          refine lintegral_congr fun t => ?_
          calc ∫⁻ c, ENNReal.ofReal (arthurWeight μ (Y (leviCoset f _ _ hfH ((t : G) * c)
                  (Quotient.mk _ m))) * rG (leviCoset f _ _ hfH ((t : G) * c)
                  (Quotient.mk _ m))) ∂dk
              = ∫⁻ _c, ENNReal.ofReal (wM * lat.indicator (fun _ => (1 : ℝ))
                  ((t : G)⁻¹ • Z)) ∂dk :=
                lintegral_congr fun c => by rw [hY m t c, hZ t c]
            _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal c0 *
            ∫⁻ N, ENNReal.ofReal (wM * lat.indicator (fun _ => (1 : ℝ)) (Z + N)) ∂dn := hCm
      _ = ENNReal.ofReal c0 * ENNReal.ofReal (wM * rM (Quotient.mk _ m)) := by
          congr 1
          rw [hrMm]
          by_cases hmem : Z ∈ lat
          · have hint : ∀ N : n, ENNReal.ofReal (wM * lat.indicator (fun _ => (1 : ℝ)) (Z + N)) =
                {N : n | (N : 𝔤) ∈ lat}.indicator (fun _ => ENNReal.ofReal wM) N := by
              intro N
              by_cases hN : (N : 𝔤) ∈ lat
              · have hZN : Z + N ∈ lat := (hsplitZ _ N.2).2 ⟨hmem, hN⟩
                rw [Set.indicator_of_mem hZN, Set.indicator_of_mem (show N ∈ {N : n | (N : 𝔤) ∈ lat}
                  from hN), mul_one]
              · have hZN : Z + N ∉ lat := fun h => hN ((hsplitZ _ N.2).1 h).2
                rw [Set.indicator_of_notMem hZN, Set.indicator_of_notMem (show N ∉ {N : n |
                  (N : 𝔤) ∈ lat} from hN), mul_zero, ENNReal.ofReal_zero]
            rw [lintegral_congr hint, lintegral_indicator_const (s := {N : n | (N : 𝔤) ∈ lat})
              (measurable_subtype_coe hlat) _, hvol, mul_one, Set.indicator_of_mem hmem, mul_one]
          · have hint : ∀ N : n,
                ENNReal.ofReal (wM * lat.indicator (fun _ => (1 : ℝ)) (Z + N)) = 0 := by
              intro N
              have hZN : Z + N ∉ lat := fun h => hmem ((hsplitZ _ N.2).1 h).1
              rw [Set.indicator_of_notMem hZN, mul_zero, ENNReal.ofReal_zero]
            rw [lintegral_congr hint, lintegral_zero, Set.indicator_of_notMem hmem, mul_zero,
              ENNReal.ofReal_zero]
      _ = ENNReal.ofReal c0 * ENNReal.ofReal (arthurWeight μM (YM (Quotient.mk _ m)) *
            rM (Quotient.mk _ m)) := rfl
  have hDpos : 0 < lieDiscriminantFactor F (e x) :=
    Real.sqrt_pos.2 ((LocalField.residueNormalizedAbsoluteValue F).pos hD)
  have hc0 : 0 ≤ c0 := div_nonneg (Real.sqrt_nonneg _) hDpos.le
  have hGint : orbitFunction G (e x) (unitTest lat) = fun q => (rG q : ℂ) := by
    funext q; exact orbitFunction_unitTest_eq _ _ q
  have hMint : orbitFunction M x (unitTest (e ⁻¹' lat)) = fun q => (rM q : ℂ) := by
    funext q; exact orbitFunction_unitTest_eq _ _ q
  unfold weightedLieIntegral
  rw [hGint, hMint,
    arthurIntegral_unitTest_eq ν μ Y rG hwY hrG (orbitFunction_indicator_nonneg _ _),
    arthurIntegral_unitTest_eq νM μM YM rM hwYM hrM (orbitFunction_indicator_nonneg _ _),
    hmain, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, hc0_def]
  have hne : (lieDiscriminantFactor F (e x) : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  push_cast
  field_simp

end Langlands.Endoscopy.Weighted
