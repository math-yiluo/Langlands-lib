import Langlands.Covering.KazhdanPatterson.KPComplexSimpleIntegrability
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension

/-!
# Flat families through a vector, along a line, and the intertwined vector

See the Markdown page of this module.
-/

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Complex
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.SimpleLineFamily

open Langlands.GeneralLinear
open Langlands.Archimedean
open Langlands.LocalFactor.Archimedean (complexStandardMeasure ComplexCharacterData)
open Langlands.Archimedean.ComplexSwapJacquet (chart KFs mem_of_mem_kFs)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (extension extension_iwasawa
  contMDiff_extension exists_iwasawa_mul eq_of_eqOn_unitary)
open Langlands.Global.RankinSelbergGlobal.ComplexCompactProfileFamily (characterList)

variable {r : ℕ}

/-! ## Spherical powers -/

/-- The spherical function `diag(a) u κ ↦ ∏ₗ (|aₗ|²)^{wₗ}` (the extension of the constant `1`
on `U(r)` with exponents `w`). -/
def sphPow (w : Fin r → ℂ) : Langlands.GeneralLinear r ℂ → ℂ :=
  extension w (fun _ => 1)

theorem normSq_pos (z : ℂˣ) : 0 < ‖(z : ℂ)‖ ^ 2 :=
  pow_pos (norm_pos_iff.mpr z.ne_zero) 2

theorem normSq_ne_zero (z : ℂˣ) : (((‖(z : ℂ)‖ ^ 2 : ℝ)) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (normSq_pos z).ne'

theorem sphPow_iwasawa (w : Fin r → ℂ) (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ)
    {κ : Langlands.GeneralLinear r ℂ} (hκ : κ ∈ unitaryCompact ℂ r) :
    sphPow w ((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) * κ) =
      ∏ l : Fin r, ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ w l := by
  rw [sphPow, extension_iwasawa w _ a u hκ, mul_one]

theorem contMDiff_sphPow (w : Fin r → ℂ) :
    ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ (sphPow w) :=
  contMDiff_extension w (P := 1) fun _ => by simp

theorem sphPow_mul_left (w : Fin r → ℂ) (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ)
    (g : Langlands.GeneralLinear r ℂ) :
    sphPow w ((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) * g) =
      (∏ l : Fin r, ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ w l) * sphPow w g := by
  obtain ⟨a', u', κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  obtain ⟨u'', hu''⟩ := exists_iwasawa_mul a a' u u'
  have hx : (Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
      (u : Langlands.GeneralLinear r ℂ) *
        ((Iwasawa.diagonalUnits a' : Langlands.GeneralLinear r ℂ) *
          (u' : Langlands.GeneralLinear r ℂ) * κ) =
      (Iwasawa.diagonalUnits (fun l => a l * a' l) : Langlands.GeneralLinear r ℂ) *
        (u'' : Langlands.GeneralLinear r ℂ) * κ := by
    rw [← hu'']
    simp only [mul_assoc]
  rw [hx, sphPow_iwasawa w _ _ hκ, sphPow_iwasawa w _ _ hκ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Units.val_mul, norm_mul, mul_pow, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]

theorem sphPow_unitary (w : Fin r → ℂ) {κ : Langlands.GeneralLinear r ℂ}
    (hκ : κ ∈ unitaryCompact ℂ r) : sphPow w κ = 1 := by
  have h := sphPow_iwasawa w (fun _ => 1) 1 hκ
  have h1 : (Iwasawa.diagonalUnits (fun _ : Fin r => (1 : ℂˣ)) :
      Langlands.GeneralLinear r ℂ) = 1 := map_one _
  rw [h1, OneMemClass.coe_one, one_mul, one_mul] at h
  rw [h]
  simp

theorem sphPow_mul_unitary (w : Fin r → ℂ) (x : Langlands.GeneralLinear r ℂ)
    {κ : Langlands.GeneralLinear r ℂ} (hκ : κ ∈ unitaryCompact ℂ r) :
    sphPow w (x * κ) = sphPow w x := by
  obtain ⟨a, u, κ', hκ', rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [mul_assoc _ κ' κ, sphPow_iwasawa w a u (mul_mem hκ' hκ), sphPow_iwasawa w a u hκ']

theorem sphPow_add (w w' : Fin r → ℂ) (x : Langlands.GeneralLinear r ℂ) :
    sphPow (w + w') x = sphPow w x * sphPow w' x := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [sphPow_iwasawa _ _ _ hκ, sphPow_iwasawa _ _ _ hκ, sphPow_iwasawa _ _ _ hκ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.add_apply, Complex.cpow_add _ _ (normSq_ne_zero (a l))]

theorem sphPow_zero (x : Langlands.GeneralLinear r ℂ) : sphPow (0 : Fin r → ℂ) x = 1 := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [sphPow_iwasawa _ _ _ hκ]
  simp

theorem sphPow_ne_zero (w : Fin r → ℂ) (x : Langlands.GeneralLinear r ℂ) : sphPow w x ≠ 0 := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [sphPow_iwasawa _ _ _ hκ]
  refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
  rw [Complex.cpow_def_of_ne_zero (normSq_ne_zero (a l))]
  exact Complex.exp_ne_zero _

/-- `log |sphPow c x|` for a real exponent vector `c`. -/
def logSph (c : Fin r → ℝ) (x : Langlands.GeneralLinear r ℂ) : ℝ :=
  Real.log ‖sphPow (fun l => (c l : ℂ)) x‖

/-- Along the complex line through a real direction `c`, spherical powers are exponentials:
`sphPow (z c) = exp(z · logSph c)`. -/
theorem sphPow_line (c : Fin r → ℝ) (z : ℂ) (x : Langlands.GeneralLinear r ℂ) :
    sphPow (fun l => z * c l) x = Complex.exp (z * logSph c x) := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [logSph, sphPow_iwasawa _ _ _ hκ, sphPow_iwasawa _ _ _ hκ, norm_prod]
  have ht := fun l => normSq_pos (a l)
  simp_rw [Complex.norm_cpow_eq_rpow_re_of_pos (ht _), Complex.ofReal_re]
  rw [Real.log_prod (fun l _ => (Real.rpow_pos_of_pos (ht l) _).ne')]
  simp_rw [Real.log_rpow (ht _)]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Complex.cpow_def_of_ne_zero (normSq_ne_zero (a l)), ← Complex.ofReal_log (ht l).le]
  congr 1
  ring

theorem contDiff_logSph_comp (c : Fin r → ℝ) {T : ℂ → Langlands.GeneralLinear r ℂ}
    (hT : ContDiff ℝ ∞ fun w => (T w : Matrix (Fin r) (Fin r) ℂ)) :
    ContDiff ℝ ∞ fun w => logSph c (T w) := by
  have h := ComplexSwapJacquet.contDiff_apply_of_val (contMDiff_sphPow (fun l => (c l : ℂ))) hT
  have hne : ∀ w, sphPow (fun l => (c l : ℂ)) (T w) ≠ 0 := fun w => sphPow_ne_zero _ _
  exact (h.norm ℝ hne).log fun w => norm_ne_zero_iff.mpr (hne w)

/-! ## The flat family through a vector -/

/-- The family `u ↦ h₀ · sphPow (u - u₀)` through `h₀` at `u₀`. -/
def lineFamily (h₀ : Langlands.GeneralLinear r ℂ → ℂ) (u₀ : Fin r → ℂ) (u : Fin r → ℂ) :
    Langlands.GeneralLinear r ℂ → ℂ :=
  fun x => h₀ x * sphPow (u - u₀) x

theorem principalSeriesCharacter_mul_prod (k : Fin r → ℤ) (u₀ u : Fin r → ℂ)
    (a : Fin r → ℂˣ) :
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k u₀) a *
        ∏ l : Fin r, ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (u - u₀) l =
      principalSeriesCharacter ℂ r (kpComplexCharacterFamily k u) a := by
  unfold principalSeriesCharacter
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [SimpleFiber.kpComplexCharacterFamily_apply, SimpleFiber.kpComplexCharacterFamily_apply]
  unfold kpComplexCharacter
  have hc : ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (u₀ l) * ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ((u - u₀) l) =
      ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (u l) := by
    rw [← Complex.cpow_add _ _ (normSq_ne_zero (a l)), Pi.sub_apply, add_sub_cancel]
  rw [← hc]
  ring

theorem lineFamily_mem {k : Fin r → ℤ} {u₀ : Fin r → ℂ} {h₀ : Langlands.GeneralLinear r ℂ → ℂ}
    (hh₀ : h₀ ∈ principalSeries ℂ r (kpComplexCharacterFamily k u₀)) (u : Fin r → ℂ) :
    lineFamily h₀ u₀ u ∈ principalSeries ℂ r (kpComplexCharacterFamily k u) := by
  refine ⟨contMDiff_of_contDiffOn ((contDiffOn_unitsExtension hh₀.1).mul
    (contDiffOn_unitsExtension (contMDiff_sphPow (u - u₀)))) fun g => ?_, fun a n g => ?_⟩
  · simp only [lineFamily, unitsExtension_val]
  · simp only [lineFamily]
    rw [hh₀.2 a n g, sphPow_mul_left, ← principalSeriesCharacter_mul_prod k u₀ u a]
    ring

theorem lineFamily_unitary (h₀ : Langlands.GeneralLinear r ℂ → ℂ) (u₀ u : Fin r → ℂ)
    {κ : Langlands.GeneralLinear r ℂ} (hκ : κ ∈ unitaryCompact ℂ r) :
    lineFamily h₀ u₀ u κ = h₀ κ := by
  simp only [lineFamily, sphPow_unitary _ hκ, mul_one]

theorem isKPComplexFlatFamily_lineFamily {k : Fin r → ℤ} {u₀ : Fin r → ℂ}
    {h₀ : Langlands.GeneralLinear r ℂ → ℂ}
    (hh₀ : h₀ ∈ principalSeries ℂ r (kpComplexCharacterFamily k u₀)) :
    IsKPComplexFlatFamily k (lineFamily h₀ u₀) :=
  ⟨lineFamily_mem hh₀, fun u u' κ hκ => by
    rw [lineFamily_unitary _ _ _ hκ, lineFamily_unitary _ _ _ hκ]⟩

theorem lineFamily_self (h₀ : Langlands.GeneralLinear r ℂ → ℂ) (u₀ : Fin r → ℂ) :
    lineFamily h₀ u₀ u₀ = h₀ := by
  funext x
  simp only [lineFamily, sub_self, sphPow_zero, mul_one]

/-- Along the line `u₀ + z c` with a real direction `c`, the family is `h₀ · exp(z · logSph c)`. -/
theorem lineFamily_line (h₀ : Langlands.GeneralLinear r ℂ → ℂ) (u₀ : Fin r → ℂ)
    (c : Fin r → ℝ) (z : ℂ) (x : Langlands.GeneralLinear r ℂ) :
    lineFamily h₀ u₀ (u₀ + fun l => z * c l) x = h₀ x * Complex.exp (z * logSph c x) := by
  simp only [lineFamily, add_sub_cancel_left, sphPow_line]

/-! ## Members of a flat family are `U(r)`-finite together -/

/-- A flat family is the family through any of its members. -/
theorem eq_lineFamily {k : Fin r → ℤ} {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ}
    (hF : IsKPComplexFlatFamily k F) (s₀ s : Fin r → ℂ) :
    F s = lineFamily (F s₀) s₀ s :=
  eq_of_eqOn_unitary (hF.1 s) (lineFamily_mem (hF.1 s₀) s) fun κ hκ => by
    rw [lineFamily_unitary _ _ _ hκ, hF.2 s s₀ κ hκ]

theorem mem_kFinite {k : Fin r → ℤ} {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ}
    (hF : IsKPComplexFlatFamily k F) {s₀ : Fin r → ℂ}
    (h0 : F s₀ ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s₀))
      (unitaryCompact ℂ r)) (s : Fin r → ℂ) :
    F s ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
      (unitaryCompact ℂ r) := by
  refine Submodule.mem_inf.mpr ⟨hF.1 s, ?_⟩
  have hK := (Submodule.mem_inf.mp h0).2
  rw [mem_kFiniteVectors_iff] at hK ⊢
  set P := sphPow (s - s₀)
  let M : (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear r ℂ → ℂ) :=
    LinearMap.mulRight ℂ P
  have hrange : (Set.range fun κ : unitaryCompact ℂ r =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ) (κ : Langlands.GeneralLinear r ℂ)
        (F s)) =
      M '' Set.range fun κ : unitaryCompact ℂ r =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ)
          (κ : Langlands.GeneralLinear r ℂ) (F s₀) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun κ => funext fun x => ?_)
    change F s (x * κ) = F s₀ (x * κ) * P x
    rw [eq_lineFamily hF s₀ s]
    simp only [lineFamily, P]
    rw [sphPow_mul_unitary _ _ κ.2]
  rw [hrange, Submodule.span_image]
  exact Module.Finite.map _ _

/-! ## The intertwined vector -/

section Lists

variable {α : Type*}

theorem ofFn_eq_take_append (E : Fin r → α) {i j : Fin r} (hj : (j : ℕ) = i + 1) :
    List.ofFn E = (List.ofFn E).take i ++ E i :: E j :: (List.ofFn E).drop (i + 2) := by
  have hjr := j.2
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons,
      List.length_drop]
    omega
  · intro l hl hl'
    simp only [List.length_ofFn] at hl
    rw [List.getElem_ofFn]
    rcases lt_trichotomy l i with h | h | h
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_ofFn]
      have : l - min (i : ℕ) r = 0 := by omega
      simp only [this, List.getElem_cons_zero]
      congr 1
      exact Fin.ext h
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_ofFn]
      rcases Nat.lt_or_ge l (i + 2) with h2 | h2
      · have : l - min (i : ℕ) r = 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1
        exact Fin.ext (by simp; omega)
      · have : l - min (i : ℕ) r = (l - (i + 2)) + 1 + 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
        congr 1
        exact Fin.ext (by simp; omega)

theorem ofFn_comp_swap (E : Fin r → α) {i j : Fin r} (hj : (j : ℕ) = i + 1) :
    List.ofFn (E ∘ Equiv.swap i j) =
      (List.ofFn E).take i ++ E j :: E i :: (List.ofFn E).drop (i + 2) := by
  have hjr := j.2
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons,
      List.length_drop]
    omega
  · intro l hl hl'
    simp only [List.length_ofFn] at hl
    rw [List.getElem_ofFn, Function.comp_apply]
    rcases lt_trichotomy l i with h | h | h
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn,
        Equiv.swap_apply_of_ne_of_ne (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)
          (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_ofFn]
      have : l - min (i : ℕ) r = 0 := by omega
      simp only [this, List.getElem_cons_zero]
      rw [show (⟨l, hl⟩ : Fin r) = i from Fin.ext h, Equiv.swap_apply_left]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_ofFn]
      rcases Nat.lt_or_ge l (i + 2) with h2 | h2
      · have : l - min (i : ℕ) r = 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [show (⟨l, hl⟩ : Fin r) = j from Fin.ext (by simp; omega), Equiv.swap_apply_right]
      · have : l - min (i : ℕ) r = (l - (i + 2)) + 1 + 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
        rw [Equiv.swap_apply_of_ne_of_ne (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)
          (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
        congr 1
        exact Fin.ext (by simp; omega)

end Lists

/-- The intertwining integral of `τ = (i j)` is twice the chart integral with Lebesgue
measure. -/
theorem intertwiningIntegral_swap_apply {i j : Fin r} (hj : (j : ℕ) = i + 1)
    (f : Langlands.GeneralLinear r ℂ → ℂ) (g : Langlands.GeneralLinear r ℂ) :
    kpComplexIntertwiningIntegral (Equiv.swap i j) f g =
      2 * ∫ v, f (chart i j hj v * g) := by
  let _ := SimpleStages.rootUnique hj
  have hmp : MeasurePreserving
      (MeasurableEquiv.funUnique (InversionRoot (Equiv.swap i j)) ℂ).symm
      complexStandardMeasure.measure
      (kpComplexCoordinateMeasure (InversionRoot (Equiv.swap i j))) := by
    rw [kpComplexCoordinateMeasure]
    convert (measurePreserving_funUnique complexStandardMeasure.measure
      (InversionRoot (Equiv.swap i j))).symm _
  have hsymm : ∀ v : ℂ, (MeasurableEquiv.funUnique (InversionRoot (Equiv.swap i j)) ℂ).symm v =
      fun _ => v := fun v => by
    funext p
    simp [MeasurableEquiv.funUnique_symm_apply, uniqueElim_const]
  rw [kpComplexIntertwiningIntegral, ← hmp.integral_comp']
  simp only [hsymm, SimpleStages.permutation_swap_inv_mul hj]
  rw [SimpleStages.complexStandardMeasure_measure, Langlands.LocalFactor.ComplexTate.measure,
    integral_smul_measure]
  simp

/-- **The intertwined vector.** For a `U(r)`-finite `f` in the principal series of `(k, s)` with
`Re(sᵢ - sⱼ) > 0`, the intertwining integral `I_τ f` is a `U(r)`-finite function of the principal
series of `(k ∘ τ, s ∘ τ)`. -/
theorem intertwiningIntegral_mem {k : Fin r → ℤ} {s : Fin r → ℂ}
    {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
      (unitaryCompact ℂ r))
    {i j : Fin r} (hj : (j : ℕ) = i + 1) (hs : 0 < (s i - s j).re) :
    kpComplexIntertwiningIntegral (Equiv.swap i j) f ∈
      kFiniteFunctions (principalSeries ℂ r
        (kpComplexCharacterFamily (k ∘ Equiv.swap i j) (s ∘ Equiv.swap i j)))
        (unitaryCompact ℂ r) := by
  set E : Fin r → ComplexCharacterData := fun l => characterOfParams (k l) (s l) with hE
  set pre := (List.ofFn E).take i
  set post := (List.ofFn E).drop (i + 2)
  have hds : characterList k s = pre ++ E i :: E j :: post := ofFn_eq_take_append E hj
  have hes : characterList (k ∘ Equiv.swap i j) (s ∘ Equiv.swap i j) =
      pre ++ E j :: E i :: post := ofFn_comp_swap E hj
  have hn : (pre ++ E i :: E j :: post).length = r := by
    rw [← hds]
    simp [characterList]
  have hi : (i : ℕ) = pre.length := by
    have := i.2
    simp only [pre, List.length_take, List.length_ofFn]
    omega
  have hre : 0 < ((E i).exponent - (E j).exponent).re := by
    simpa [E, characterOfParams] using hs
  obtain ⟨T, -, -, hT⟩ :=
    ComplexSwapJacquet.exists_strictSwapIntertwining_apply hj pre post (E i) (E j) hn hi hre
  have hf' : f ∈ KFs r (pre ++ E i :: E j :: post) := by
    rw [← hds]
    have h := kFiniteFunctions_kpComplexCharacterFamily k s
    rw [h] at hf
    exact hf
  have hTf : (T ⟨f, hf'⟩ : Langlands.GeneralLinear r ℂ → ℂ) ∈
      KFs r (characterList (k ∘ Equiv.swap i j) (s ∘ Equiv.swap i j)) := by
    rw [hes]
    exact (T ⟨f, hf'⟩).2
  have heq : kpComplexIntertwiningIntegral (Equiv.swap i j) f =
      (2 : ℂ) • (T ⟨f, hf'⟩ : Langlands.GeneralLinear r ℂ → ℂ) := by
    funext g
    rw [intertwiningIntegral_swap_apply hj, Pi.smul_apply, smul_eq_mul, hT]
    rfl
  rw [heq, kFiniteFunctions_kpComplexCharacterFamily]
  exact Submodule.smul_mem _ _ hTf

end Langlands.KazhdanPatterson.SimpleLineFamily
