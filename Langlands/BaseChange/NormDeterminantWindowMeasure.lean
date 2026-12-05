import Langlands.BaseChange.DeterminantWindowOrbit
import Langlands.BaseChange.SupercuspidalWindowSchurOrthogonality
import Langlands.BaseChange.CentralDegreeWindowMeasure

/-! # The norm determinant window on the central quotient -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory

universe u v

section NormOrderScale

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (E : Type v) [Field E] [Algebra F E]

/-- The order of the field norm of a unit, in multiplicative notation. -/
private def orderOfNorm : Eˣ →* Multiplicative ℤ :=
  (Plancherel.fieldOrderUnits F).comp (Units.map (Algebra.norm F : E →* F))

private theorem orderOfNorm_toAdd (a : Eˣ) :
    (orderOfNorm F E a).toAdd = (LocalFieldData.ofInstances F).ord (Algebra.norm F (a : E)) :=
  Plancherel.fieldOrderUnits_toAdd F _

variable [Module.Finite F E]

private theorem orderOfNorm_algebraMap (a : Fˣ) :
    (orderOfNorm F E (Units.map (algebraMap F E : F →* E) a)).toAdd =
      (Module.finrank F E : ℤ) * (LocalFieldData.ofInstances F).ord (a : F) := by
  rw [orderOfNorm_toAdd]
  change (LocalFieldData.ofInstances F).ord (Algebra.norm F (algebraMap F E (a : F))) = _
  rw [Algebra.norm_algebraMap, ← zpow_natCast, LocalFieldData.ord_zpow]

variable [TopologicalSpace E] [IsModuleTopology F E]

private theorem isLocallyConstant_orderOfNorm : IsLocallyConstant (orderOfNorm F E) :=
  (Plancherel.fieldOrderUnits_isLocallyConstant F).comp_continuous
    ((continuous_algebraNorm_of_isModuleTopology (F := F) (E := E)).units_map
      (Algebra.norm F : E →* F))

/-- The norm order is a nonzero multiple of the extension field's normalized order. -/
private theorem exists_orderOfNorm_scale [ValuativeRel E] [IsNonarchimedeanLocalField E] :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ a : Eˣ,
      (orderOfNorm F E a).toAdd = (LocalFieldData.ofInstances E).ord (a : E) * c := by
  let T := LocalFieldData.ofInstances E
  let N := orderOfNorm F E
  let K := T.ordUnits.ker
  -- The homomorphism has finite image on the compact valuation-ring units.
  have hcompact : IsCompact (K : Set Eˣ) := by
    change IsCompact {a : Eˣ | T.ord (a : E) = 0}
    simp only [T.ord_eq_zero_iff_normalizedAbs]
    exact T.isCompact_normalizedAbs_eq_one_units
  have hfinite := (hcompact.image (isLocallyConstant_orderOfNorm F E).continuous).finite_of_discrete
  have htrivial (a : Eˣ) (ha : a ∈ K) : N a = 1 := by
    apply IsOfFinOrder.eq_one'
    apply finite_powers.mp
    refine hfinite.subset ?_
    intro b hb
    obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff b (N a)).mp hb
    exact ⟨a ^ j, K.pow_mem ha j, map_pow N a j⟩
  have hscale (a : Eˣ) :
      (N a).toAdd = T.ord (a : E) * (N T.uniformizerUnit).toAdd := by
    let j := T.ord (a : E)
    let t := a * T.uniformizerUnit ^ (-j)
    have ht : t ∈ K := by
      change (T.ordUnits (a * T.uniformizerUnit ^ (-j))).toAdd = 0
      rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow,
        T.ordUnits_apply, T.ordUnits_apply, T.uniformizerUnit_val, T.ord_uniformizer]
      simp [j]
    have ha : a = t * T.uniformizerUnit ^ j := by
      change a = (a * T.uniformizerUnit ^ (-j)) * T.uniformizerUnit ^ j
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    calc
      (N a).toAdd = (N (t * T.uniformizerUnit ^ j)).toAdd := congrArg (fun b => (N b).toAdd) ha
      _ = _ := by rw [map_mul, htrivial t ht, one_mul, map_zpow, Int.toAdd_zpow, mul_comm]
  refine ⟨(N T.uniformizerUnit).toAdd, ?_, hscale⟩
  intro hzero
  let TF := LocalFieldData.ofInstances F
  let a := Units.map (algebraMap F E : F →* E) TF.uniformizerUnit
  have ha : (N a).toAdd = (Module.finrank F E : ℤ) := by
    rw [show (N a).toAdd = (orderOfNorm F E a).toAdd from rfl, orderOfNorm_algebraMap,
      TF.uniformizerUnit_val, TF.ord_uniformizer, mul_one]
  have hd := hscale a
  rw [ha, hzero, mul_zero] at hd
  have hdegree : (Module.finrank F E : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'
  exact hdegree hd

/-- The order of the norm determinant is a nonzero integer multiple of the ordinary
order of the determinant in the extension field. -/
theorem exists_determinantNormOrder_scale [ValuativeRel E] [IsNonarchimedeanLocalField E]
    (n : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ g : GeneralLinear n E,
      determinantNormOrder F g = (determinantOrder E n g).toAdd * c := by
  obtain ⟨c, hc, h⟩ := exists_orderOfNorm_scale F E
  refine ⟨c, hc, fun g => ?_⟩
  change (LocalFieldData.ofInstances F).ord (Algebra.norm F (GeneralLinear.determinant g : E)) = _
  rw [← orderOfNorm_toAdd F E]
  have he : (determinantOrder E n g).toAdd =
      (LocalFieldData.ofInstances E).ord (GeneralLinear.determinant g : E) :=
    Plancherel.fieldOrderUnits_toAdd E _
  rw [he]
  exact h (GeneralLinear.determinant g)

end NormOrderScale

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {F : Type v} [Field F] [Algebra K F] {n : ℕ}

/-- The norm determinant order in multiplicative notation. -/
def normDeterminantOrderHom : GeneralLinear n F →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (determinantNormOrder K g)
  map_one' := congrArg Multiplicative.ofAdd determinantNormOrder_one
  map_mul' x y := congrArg Multiplicative.ofAdd (determinantNormOrder_mul x y)

theorem determinantWindow_eq_indicator_degreeWindow (k : ℕ) :
    (determinantWindow K k : GeneralLinear n F → ℂ) =
      (degreeWindow (normDeterminantOrderHom (K := K)) k 0).indicator (fun _ => 1) := by
  funext g
  rw [determinantWindow_eq_ite]
  simp only [Set.indicator, degreeWindow, Set.mem_Ico, Set.mem_ofPred_eq, zero_add]; rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Module.Finite K F] [IsModuleTopology K F]

theorem isOpen_degreeWindow_normDeterminantOrder (k : ℕ) :
    IsOpen (degreeWindow (normDeterminantOrderHom (K := K) (F := F) (n := n)) k 0) := by
  change IsOpen {g : GeneralLinear n F | determinantNormOrder K g ∈ Set.Ico (0 : ℤ) (0 + (k : ℤ))}
  exact isLocallyConstant_determinantNormOrder _

/-- The norm determinant window bounds the ordinary determinant order. -/
theorem abs_determinantOrder_le_of_mem_normWindow (k : ℕ) (g : GeneralLinear n F)
    (hg : g ∈ degreeWindow (normDeterminantOrderHom (K := K)) k 0) :
    |(determinantOrder F n g).toAdd| ≤ (k : ℤ) := by
  obtain ⟨c, hc, h⟩ := exists_determinantNormOrder_scale K F n
  have hnonneg : 0 ≤ determinantNormOrder K g := hg.1
  have hlt : determinantNormOrder K g < (k : ℤ) := by
    have h2 := hg.2
    rw [zero_add] at h2
    exact h2
  calc
    |(determinantOrder F n g).toAdd| ≤ |(determinantOrder F n g).toAdd| * |c| :=
      le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hc)
    _ = |determinantNormOrder K g| := by rw [h, abs_mul]
    _ ≤ (k : ℤ) := (abs_of_nonneg hnonneg).trans_le hlt.le

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]

/-- Haar measure restricted to the norm determinant window and pushed to `G / Z(G)`. -/
def normDeterminantWindowMeasure (k : ℕ) (μ : Measure (GeneralLinear n F)) :
    Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) :=
  centralDegreeWindowMeasure F n (normDeterminantOrderHom (K := K)) k μ

/-- A window whose width is the norm determinant order of a scalar gives a Haar
measure on the central quotient. -/
theorem normDeterminantWindowMeasure_isHaarMeasure (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (z : Fˣ) (hz : determinantNormOrder K (GeneralLinear.scalar z : GeneralLinear n F) = k)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] :
    (normDeterminantWindowMeasure (K := K) k μ).IsHaarMeasure :=
  centralDegreeWindowMeasure_isHaarMeasure F n hn (normDeterminantOrderHom (K := K))
    isLocallyConstant_determinantNormOrder.continuous hk hz μ k
    (abs_determinantOrder_le_of_mem_normWindow (K := K) k)

end Langlands.BaseChange
