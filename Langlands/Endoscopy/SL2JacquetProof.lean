import Langlands.Endoscopy.SL2FamilyProof
import Langlands.Endoscopy.SL2ContinuationProof
import Langlands.Endoscopy.SL2Jacquet

/-! # Continuation of the SL₂ Jacquet integral by unipotent differences -/

noncomputable section

open MeasureTheory Topology Filter Langlands.HarmonicAnalysis
open Langlands.GroupScheme.SplitExistence Langlands.Endoscopy.TateRecovery

namespace Langlands.Endoscopy.SL2

universe u

section Group

variable {F : Type u} [Field F]

theorem sl2Upper_add (b t : F) : (sl2Upper (b + t) : G F) = sl2Upper b * sl2Upper t := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [sl2Upper, Fin.sum_univ_two, add_comm]

theorem difference_difference (t u : F) (f : G F → ℂ) :
    difference t (difference u f) = difference u (difference t f) := by
  funext g
  simp only [difference, mul_assoc, ← sl2Upper_add]
  rw [add_comm u t]
  ring

theorem difference_translate (t u : F) (f : G F → ℂ) :
    difference t (fun g => f (g * sl2Upper u)) = fun g => difference t f (g * sl2Upper u) := by
  funext g
  simp only [difference, mul_assoc, ← sl2Upper_add]
  rw [add_comm u t]

theorem difference_add (t : F) (f h : G F → ℂ) :
    difference t (f + h) = difference t f + difference t h := by
  funext g
  simp only [difference, Pi.add_apply]
  ring

theorem difference_smul (t : F) (c : ℂ) (f : G F → ℂ) :
    difference t (c • f) = c • difference t f := by
  funext g
  simp only [difference, Pi.smul_apply, smul_eq_mul]
  ring

end Group

section Topology

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

omit [IsTopologicalRing F] in
theorem continuous_sl2Upper : Continuous (fun b : F => (sl2Upper b : G F)) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [sl2Upper] <;> fun_prop

theorem continuous_chart : Continuous (chart : F → G F) :=
  continuous_const.mul continuous_sl2Upper

end Topology

section LocalField

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

section Sections

variable {χ : Quasicharacter F} {s : ℂ}

theorem IsSection.upper_mul {f : G F → ℂ} (hf : IsSection χ s f) (t : F) (g : G F) :
    f (sl2Upper t * g) = f g := by
  obtain ⟨v, rfl⟩ := hf
  have hmem : (sl2Upper t : G F) ∈ B F := by
    change ((sl2Upper t : G F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp [sl2Upper]
  have hp : first F ⟨sl2Upper t, hmem⟩ = 1 := by
    apply Units.ext
    rw [first_val]
    simp [sl2Upper]
  have := v.1.2 ⟨sl2Upper t, hmem⟩ g
  have h00 : ((sl2Upper t : G F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by simp [sl2Upper]
  simpa [sectionValue, halfModulus, inducing, characterRepresentation, twist, hp, h00] using this

theorem IsSection.isLocallyConstant {f : G F → ℂ} (hf : IsSection χ s f) :
    IsLocallyConstant f := by
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨K, hK⟩ := v.property
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun k => x * k) '' (K : Set (G F)), isOpenMap_mul_left x _ K.isOpen,
    ⟨1, K.one_mem, mul_one x⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact congrFun (congrArg Subtype.val (hK ⟨k, hk⟩)) x

theorem IsSection.continuous_chart {f : G F → ℂ} (hf : IsSection χ s f) :
    Continuous fun b : F => f (chart b) :=
  hf.isLocallyConstant.continuous.comp SL2.continuous_chart

theorem IsSection.difference {f : G F → ℂ} (hf : IsSection χ s f) (t : F) :
    IsSection χ s (difference t f) :=
  hf.sub (hf.translate (sl2Upper t))

theorem difference_one {f : G F → ℂ} (hf : IsSection χ s f) (t : F) :
    difference t f 1 = 0 := by
  have h := hf.upper_mul t 1
  rw [mul_one] at h
  simp [difference, h]

end Sections

theorem exists_valuation_le_of_isCompact {S : Set F} (hS : IsCompact S) :
    ∃ γ : ValuativeRel.ValueGroupWithZero F, S ⊆ {x | ValuativeRel.valuation F x ≤ γ} := by
  obtain ⟨T, -, hT⟩ := hS.elim_nhds_subcover
    (fun x => {y | ValuativeRel.valuation F (y - x) < 1})
    (fun x _ => (IsValuativeTopology.hasBasis_nhds' x).mem_of_mem one_ne_zero)
  obtain ⟨M, hM⟩ := Finset.exists_le (T.image (ValuativeRel.valuation F))
  refine ⟨max M 1, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hT hy)
  have hxM : ValuativeRel.valuation F x ≤ M := hM _ (Finset.mem_image_of_mem _ hx)
  have h := (ValuativeRel.valuation F).map_add (y - x) x
  rw [sub_add_cancel] at h
  exact h.trans (max_le ((le_of_lt hyx).trans (le_max_right _ _)) (hxM.trans (le_max_left _ _)))

variable [MeasurableSpace F] [BorelSpace F]

theorem integral_sub_translate_eq_zero (μ : AdditiveHaarMeasure F) {g : F → ℂ}
    (hg : Continuous g) (t : F) (hc : HasCompactSupport fun b => g b - g (b + t)) :
    ∫ b, (g b - g (b + t)) ∂μ.measure = 0 := by
  obtain ⟨γ, hγ⟩ := exists_valuation_le_of_isCompact
    (hc.isCompact.union (isCompact_singleton (x := t)))
  set S := {x : F | ValuativeRel.valuation F x ≤ γ} with hS
  have hSc : IsCompact S := IsNonarchimedeanLocalField.isCompact_closedBall F γ
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have ht : ValuativeRel.valuation F t ≤ γ := hγ (Set.mem_union_right _ rfl)
  have hmem : ∀ b, b + t ∈ S ↔ b ∈ S := by
    intro b
    constructor
    · intro h
      have h' := (ValuativeRel.valuation F).map_sub (b + t) t
      rw [add_sub_cancel_right] at h'
      exact h'.trans (max_le h ht)
    · intro h
      exact ((ValuativeRel.valuation F).map_add b t).trans (max_le h ht)
  have heq : (fun b => g b - g (b + t)) = fun b => S.indicator g b - S.indicator g (b + t) := by
    funext b
    by_cases hb : b ∈ S
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem ((hmem b).2 hb)]
    · rw [Set.indicator_of_notMem hb,
        Set.indicator_of_notMem (fun h => hb ((hmem b).1 h)), sub_zero]
      by_contra hne
      exact hb (hγ (Set.mem_union_left _ (subset_tsupport _ hne)))
  have hint : Integrable (S.indicator g) μ.measure :=
    (hg.continuousOn.integrableOn_compact hSc).integrable_indicator hSm
  rw [heq, integral_sub hint (hint.comp_add_right t), integral_add_right_eq_self, sub_self]

section Omega

variable (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)

theorem integrable_jacquet_chart (φ : SchwartzBruhat F) :
    Integrable (fun b => φ b * ψ.complex (-b)) μ.measure :=
  Continuous.integrable_of_hasCompactSupport
    ((SchwartzBruhat.continuous φ).mul (ψ.continuous_complex.comp continuous_neg))
    (SchwartzBruhat.hasCompactSupport φ).mul_right

theorem omega_translate (h : G F → ℂ) (t : F) :
    omega ψ μ (fun g => h (g * sl2Upper t)) = ψ.complex t * omega ψ μ h := by
  have e := integral_add_right_eq_self (μ := μ.measure)
    (fun b => h (chart b) * ψ.complex (-b)) t
  unfold omega
  rw [← e, ← integral_const_mul]
  congr 1
  funext b
  simp only [chart_mul_upper]
  rw [show -b = t + -(b + t) by ring, AddChar.map_add_eq_mul]
  ring

theorem omega_difference {h : G F → ℂ}
    (hh : Integrable (fun b => h (chart b) * ψ.complex (-b)) μ.measure) (t : F) :
    omega ψ μ (difference t h) = (1 - ψ.complex t) * omega ψ μ h := by
  have h2 : Integrable (fun b => h (chart b * sl2Upper t) * ψ.complex (-b)) μ.measure := by
    refine ((hh.comp_add_right t).const_mul (ψ.complex t)).congr
      (Eventually.of_forall fun b => ?_)
    simp only [chart_mul_upper]
    rw [show -b = t + -(b + t) by ring, AddChar.map_add_eq_mul]
    ring
  have e := omega_translate ψ μ h t
  unfold omega at e ⊢
  simp only [difference, sub_mul]
  rw [integral_sub hh h2, e]
  ring

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [BorelSpace F] in
theorem omega_add {f h : G F → ℂ}
    (hf : Integrable (fun b => f (chart b) * ψ.complex (-b)) μ.measure)
    (hh : Integrable (fun b => h (chart b) * ψ.complex (-b)) μ.measure) :
    omega ψ μ (f + h) = omega ψ μ f + omega ψ μ h := by
  unfold omega
  simp only [Pi.add_apply, add_mul]
  exact integral_add hf hh

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [BorelSpace F] in
theorem omega_smul (c : ℂ) (f : G F → ℂ) : omega ψ μ (c • f) = c * omega ψ μ f := by
  unfold omega
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [BorelSpace F] in
theorem stableOmega_eq (f : G F → ℂ) :
    stableOmega ψ μ f = omega ψ μ (difference (exists_shift ψ).choose f) /
      (1 - ψ.complex (exists_shift ψ).choose) := rfl

theorem omega_difference_translate (t u : F) (f : G F → ℂ) :
    omega ψ μ (difference t (fun g => f (g * sl2Upper u))) =
      ψ.complex u * omega ψ μ (difference t f) := by
  rw [difference_translate, omega_translate]

theorem stableOmega_translate (f : G F → ℂ) (u : F) :
    stableOmega ψ μ (fun g => f (g * sl2Upper u)) = ψ.complex u * stableOmega ψ μ f := by
  rw [stableOmega_eq, stableOmega_eq, omega_difference_translate, mul_div_assoc]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] in
theorem one_sub_shift_ne_zero : 1 - ψ.complex (exists_shift ψ).choose ≠ 0 :=
  sub_ne_zero.mpr (exists_shift ψ).choose_spec.symm

theorem stableOmega_eq_omega {f : G F → ℂ}
    (hf : Integrable (fun b => f (chart b) * ψ.complex (-b)) μ.measure) :
    stableOmega ψ μ f = omega ψ μ f := by
  rw [stableOmega_eq, omega_difference ψ μ hf, mul_div_cancel_left₀ _ (one_sub_shift_ne_zero ψ)]

end Omega

section Family

variable {χ : Quasicharacter F}

omit [MeasurableSpace F] [BorelSpace F] in
theorem exists_difference_chart (hF : FamilyStatement F χ) {s : ℂ} {f : G F → ℂ}
    (hf : IsSection χ s f) (t : F) :
    ∃ φ : SchwartzBruhat F, difference t f = test χ s φ ∧
      ∀ b, difference t f (chart b) = φ b := by
  obtain ⟨φ, hφ⟩ := hF.1 s _ (hf.difference t) (difference_one hf t)
  exact ⟨φ, hφ, fun b => by rw [hφ, test_chart]⟩

theorem integrable_difference (hF : FamilyStatement F χ) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure F) {s : ℂ} {f : G F → ℂ} (hf : IsSection χ s f) (t : F) :
    Integrable (fun b => difference t f (chart b) * ψ.complex (-b)) μ.measure := by
  obtain ⟨φ, -, hφ⟩ := exists_difference_chart hF hf t
  simp only [hφ]
  exact integrable_jacquet_chart ψ μ φ

theorem supportedAway_of_integral_eq_zero [TotallyDisconnectedSpace F]
    {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F} (h : IsSelfDual ψ μ)
    (φ : SchwartzBruhat F) (h0 : ∫ b, φ b ∂μ.measure = 0) :
    SupportedAway (fourierTransform ψ μ φ) := by
  obtain ⟨g, hg⟩ := (scalarFourierClosure F ψ μ h).2 φ
  have hfg : (fourierTransform ψ μ φ : F → ℂ) = g := funext fun y => (hg y).symm
  rw [hfg]
  refine ⟨SchwartzBruhat.hasCompactSupport g, ?_⟩
  have hg0 : g 0 = 0 := by
    rw [hg 0]
    simp only [fourierIntegral, mul_zero, AddChar.map_zero_eq_one, one_mul]
    exact h0
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(SchwartzBruhat.locallyConstant g).eventually_eq 0] with y hy
  simp [hy, hg0]

theorem supportedAway_difference [TotallyDisconnectedSpace F] (hF : FamilyStatement F χ)
    {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F} (h : IsSelfDual ψ μ)
    {s : ℂ} {f : G F → ℂ} (hf : IsSection χ s f) (t : F) :
    ∃ φ : SchwartzBruhat F, difference t f = test χ s φ ∧
      SupportedAway (fourierTransform ψ μ φ) := by
  obtain ⟨φ, hφ, hb⟩ := exists_difference_chart hF hf t
  refine ⟨φ, hφ, supportedAway_of_integral_eq_zero h φ ?_⟩
  have hφ' : (φ : F → ℂ) = fun b => f (chart b) - f (chart (b + t)) := by
    funext b
    rw [← hb b]
    simp only [difference, chart_mul_upper]
  have hcs : HasCompactSupport fun b => f (chart b) - f (chart (b + t)) := by
    rw [← hφ']
    exact SchwartzBruhat.hasCompactSupport φ
  rw [hφ']
  exact integral_sub_translate_eq_zero μ hf.continuous_chart t hcs

theorem omega_difference_eq (hF : FamilyStatement F χ) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure F) {s : ℂ} {f : G F → ℂ} (hf : IsSection χ s f) (t : F) :
    omega ψ μ (difference t f) = (1 - ψ.complex t) * stableOmega ψ μ f := by
  have e1 := omega_difference ψ μ (integrable_difference hF ψ μ hf (exists_shift ψ).choose) t
  rw [difference_difference] at e1
  have e2 := omega_difference ψ μ (integrable_difference hF ψ μ hf t) (exists_shift ψ).choose
  rw [stableOmega_eq, mul_div_assoc', eq_div_iff (one_sub_shift_ne_zero ψ)]
  linear_combination e1 - e2

omit [MeasurableSpace F] [BorelSpace F] in
theorem IsFamily.difference (hF : FamilyStatement F χ) {f : ℂ → G F → ℂ}
    (hf : IsFamily χ f) (t : F) : IsFamily χ (fun s => difference t (f s)) :=
  hf.sub (hF.2.2.2.1 f hf (sl2Upper t))

theorem analyticOnNhd_omega_difference (hF : FamilyStatement F χ)
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F) {f : ℂ → G F → ℂ}
    (hf : IsFamily χ f) (t : F) :
    AnalyticOnNhd ℂ (fun s => omega ψ μ (difference t (f s))) Set.univ := by
  obtain ⟨n, φ, a, ha, hexp⟩ :=
    hF.2.2.2.2 _ (hf.difference hF t) (fun s => difference_one (hf.1 s) t)
  have key : (fun s => omega ψ μ (difference t (f s))) =
      fun s => ∑ i, a i s * ∫ b, φ i b * ψ.complex (-b) ∂μ.measure := by
    funext s
    unfold omega
    simp only [hexp, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]
      exact integral_const_mul _ _
    · simpa only [mul_assoc] using (integrable_jacquet_chart ψ μ (φ i)).const_mul (a i s)
  rw [key]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => (ha i).mul analyticOnNhd_const

theorem analyticOnNhd_stableOmega (hF : FamilyStatement F χ)
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F) {f : ℂ → G F → ℂ}
    (hf : IsFamily χ f) :
    AnalyticOnNhd ℂ (fun s => stableOmega ψ μ (f s)) Set.univ :=
  (analyticOnNhd_omega_difference hF ψ μ hf (exists_shift ψ).choose).div_const

theorem stableOmega_test_unitTest [TotallyDisconnectedSpace F]
    {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F} (h : IsSelfDual ψ μ)
    (χ : Quasicharacter F) (s : ℂ) :
    stableOmega ψ μ (test χ s (unitTest ψ μ h).val) = 1 := by
  have hi : Integrable (fun b => test χ s (unitTest ψ μ h).val (chart b) * ψ.complex (-b))
      μ.measure := by
    simp only [test_chart]
    exact integrable_jacquet_chart ψ μ _
  rw [stableOmega_eq_omega ψ μ hi]
  have e := congrFun (unitTest ψ μ h).property.2.2 (-1)
  have hv : (-1 : F) ∈ {x : F | ValuativeRel.valuation F x = 1} := by simp
  rw [Set.indicator_of_mem hv] at e
  refine Eq.trans ?_ e
  unfold omega
  show _ = ∫ x, ψ.complex (x * -1) * (unitTest ψ μ h).val x ∂μ.measure
  congr 1
  funext b
  rw [test_chart, mul_neg_one, mul_comm]

/-- `JacquetStatement` follows from `FamilyStatement`. -/
theorem jacquetStatement_of_familyStatement [TotallyDisconnectedSpace F]
    (χ : Quasicharacter F) (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (hF : FamilyStatement F χ) : JacquetStatement F χ ψ μ := by
  intro hself
  refine ⟨fun s f hf => ⟨supportedAway_difference hF hself hf, omega_difference_eq hF ψ μ hf,
    stableOmega_eq_omega ψ μ, stableOmega_translate ψ μ f⟩, fun s => ?_,
    fun f hf => analyticOnNhd_stableOmega hF ψ μ hf⟩
  refine ⟨{ toFun := fun v => stableOmega ψ μ (sectionValue v),
            map_add' := fun v w => ?_, map_smul' := fun c v => ?_ }, ?_, fun v => rfl⟩
  · have hv : IsSection χ s (sectionValue v) := ⟨v, rfl⟩
    have hw : IsSection χ s (sectionValue w) := ⟨w, rfl⟩
    show stableOmega ψ μ (sectionValue v + sectionValue w) = _
    rw [stableOmega_eq, stableOmega_eq, stableOmega_eq, difference_add,
      omega_add ψ μ (integrable_difference hF ψ μ hv _) (integrable_difference hF ψ μ hw _),
      add_div]
  · show stableOmega ψ μ (c • sectionValue v) = c • stableOmega ψ μ (sectionValue v)
    rw [stableOmega_eq, stableOmega_eq, difference_smul, omega_smul, smul_eq_mul, mul_div_assoc]
  · intro hℓ
    obtain ⟨v, hv⟩ := (hF.2.1 (unitTest ψ μ hself).val).1 s
    have h1 := LinearMap.congr_fun hℓ v
    change stableOmega ψ μ (sectionValue v) = 0 at h1
    rw [hv, stableOmega_test_unitTest hself] at h1
    exact one_ne_zero h1

end Family

end LocalField

/-- The SL₂ Jacquet continuation statement holds for all parameters. -/
theorem jacquet (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F] (χ : Quasicharacter F)
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F) : JacquetStatement F χ ψ μ :=
  jacquetStatement_of_familyStatement χ ψ μ (family F χ)

end Langlands.Endoscopy.SL2
