import Langlands.Endoscopy.Classification.BinaryConstantTerm

/-! # The two translates of the diagonal level -/

noncomputable section
namespace Langlands.Endoscopy.Classification.BinaryGL
open MeasureTheory GeneralLinear GeneralLinear.BlockShape HarmonicAnalysis BaseChange Hecke
open scoped Classical ENNReal
universe u

local notation "B" => BlockShape.singletons 2
variable {E : Type u} [Field E]

def leviRatio (E : Type u) [Field E] : (B).Levi E →* Eˣ where
  toFun m := determinant (m 0) / determinant (m 1)
  map_one' := by simp
  map_mul' m n := by simp [div_mul_div_comm]

theorem leviRatio_diag (a b : Eˣ) : leviRatio E (diagLevi a b) = a / b := by
  change determinant (scalar (n := 1) a) / determinant (scalar (n := 1) b) = _
  rw [det_scalar_one, det_scalar_one]

theorem diagLevi_inv_mul (x y a b : Eˣ) :
    (diagLevi x y)⁻¹ * diagLevi a b = diagLevi (x⁻¹ * a) (y⁻¹ * b) := by
  rw [diagLevi, diagLevi, diagLevi, ← map_inv, ← map_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
local notation "ν" => ValuativeRel.valuation E
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

theorem continuous_leviRatio : Continuous (leviRatio E) := by
  have hd : Continuous (determinant (n := 1) (R := E)) :=
    ((LocalFieldData.ofInstances E).generalLinearDeterminant 1).continuous
  have he (i : Fin 2) : Continuous (fun m : (B).Levi E => m i) := continuous_apply i
  exact (hd.comp (he 0)).div' (hd.comp (he 1))

theorem integral_scalar_one (a : Eˣ) :
    scalar a ∈ standardMaximalCompact E 1 ↔ a ∈ unitLevel E := by
  have hd : (scalar (n := 1) a).val.det = a.val := congrArg Units.val (det_scalar_one a)
  change _ ↔ ν a.val = 1
  rw [GeneralLinearGroup.mem_integralSubgroup, ← Conductor.mem_integralSubgroup (ν).integer 0]
  constructor
  · intro h
    rw [← hd]
    exact TorusConjugateIntegral.valuation_det_eq_one (m := 0) (v := ν) h
  · intro h
    apply TorusConjugateIntegral.mem_integralSubgroup_of_det ν
    · intro i j
      have he : i = j := by omega
      subst j
      change Matrix.scalar (Fin 1) a.val i i ∈ (ν).integer
      simp [Matrix.scalar_apply, Valuation.mem_integer_iff, h]
    · rwa [hd]

/-- The product of the two integral subgroups. -/
def leviMax (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : OpenSubgroup ((B).Levi E) where
  carrier := {m | ∀ i, m i ∈ standardMaximalCompact E 1}
  one_mem' i := (standardMaximalCompact E 1).one_mem
  mul_mem' hx hy i := (standardMaximalCompact E 1).mul_mem (hx i) (hy i)
  inv_mem' hx i := (standardMaximalCompact E 1).inv_mem (hx i)
  isOpen' := by
    have h : {m : (B).Levi E | ∀ i, m i ∈ standardMaximalCompact E 1} =
        Set.univ.pi (fun _ : Fin 2 => (standardMaximalCompact E 1 : Set (GeneralLinear 1 E))) := by
      ext m
      simp
    rw [h]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_standardMaximalCompact E 1

theorem leviMax_compact : IsCompact (leviMax E : Set ((B).Levi E)) := by
  have h : (leviMax E : Set ((B).Levi E)) =
      Set.univ.pi (fun _ : Fin 2 => (standardMaximalCompact E 1 : Set (GeneralLinear 1 E))) := by
    ext m
    change (∀ i, m i ∈ standardMaximalCompact E 1) ↔ _
    simp
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_standardMaximalCompact E 1

theorem diag_mem_leviMax (a b : Eˣ) :
    diagLevi a b ∈ leviMax E ↔ a ∈ unitLevel E ∧ b ∈ unitLevel E := by
  constructor
  · intro h
    exact ⟨(integral_scalar_one _).mp (h 0), (integral_scalar_one _).mp (h 1)⟩
  · rintro ⟨ha,hb⟩ i
    change Fin 2 at i
    fin_cases i
    · exact (integral_scalar_one _).mpr ha
    · exact (integral_scalar_one _).mpr hb

theorem leviMax_image : (leviMax E).toSubgroup.map (leviRatio E) = (unitLevel E).toSubgroup := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a,b,rfl⟩ := diagLevi_surjective m
    rw [leviRatio_diag]
    obtain ⟨ha,hb⟩ := (diag_mem_leviMax _ _).mp hm
    exact (unitLevel E).div_mem ha hb
  · intro hx
    exact ⟨diagLevi x 1, (diag_mem_leviMax _ _).mpr ⟨hx,(unitLevel E).one_mem⟩,
      by rw [leviRatio_diag, div_one]⟩

def leviLevel (U : OpenSubgroup Eˣ) : OpenSubgroup ((B).Levi E) :=
  U.comap (leviRatio E) continuous_leviRatio ⊓ leviMax E

theorem leviLevel_compact (U : OpenSubgroup Eˣ) : IsCompact (leviLevel U : Set ((B).Levi E)) :=
  leviMax_compact.of_isClosed_subset (leviLevel U).isClosed
    (show leviLevel U ≤ leviMax E from inf_le_right)

theorem leviLevel_volume [MeasurableSpace ((B).Levi E)] [BorelSpace ((B).Levi E)]
    (μ : Measure ((B).Levi E)) [μ.IsHaarMeasure] (hμ : μ (leviMax E) = 1) (U : OpenSubgroup Eˣ) :
    (levelIndex U : ℂ) * (μ.real (leviLevel U : Set ((B).Levi E)) : ℂ) = 1 := by
  have hi : (leviLevel U).toSubgroup.relIndex (leviMax E).toSubgroup = levelIndex U := by
    change (U.toSubgroup.comap (leviRatio E) ⊓ (leviMax E).toSubgroup).relIndex _ = _
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap, leviMax_image]
    rfl
  have hv := Haar.relIndex_mul_measure μ (leviMax E).toSubgroup (leviLevel U).toSubgroup
    leviMax_compact (leviMax E).isOpen (leviLevel U).isOpen (show leviLevel U ≤ leviMax E from inf_le_right)
  rw [hi, show μ ((leviMax E).toSubgroup : Set ((B).Levi E)) = 1 from hμ] at hv
  have hr := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, OpenSubgroup.coe_toSubgroup] at hr
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, measureReal_def, hr, Complex.ofReal_one]

theorem mem_leviLevel_left {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) (a b : Eˣ) :
    diagLevi a b ∈ leviLevel U ↔ b ∈ unitLevel E ∧ a / b ∈ U := by
  change leviRatio E (diagLevi a b) ∈ U ∧ diagLevi a b ∈ leviMax E ↔ _
  rw [leviRatio_diag, diag_mem_leviMax]
  refine ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, ?_, h.1⟩⟩
  simpa only [div_mul_cancel, OpenSubgroup.mem_toSubgroup] using (unitLevel E).mul_mem (hu h.2) h.1

theorem mem_leviLevel_right {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) (a b : Eˣ) :
    diagLevi a b ∈ leviLevel U ↔ a ∈ unitLevel E ∧ b / a ∈ U := by
  change leviRatio E (diagLevi a b) ∈ U ∧ diagLevi a b ∈ leviMax E ↔ _
  rw [leviRatio_diag, diag_mem_leviMax, ← OpenSubgroup.mem_toSubgroup (U := U),
    ← U.inv_mem_iff, inv_div, OpenSubgroup.mem_toSubgroup]
  refine ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, ?_⟩⟩
  simpa only [div_mul_cancel, OpenSubgroup.mem_toSubgroup] using (unitLevel E).mul_mem (hu h.2) h.1

open Hecke.TestFunction

/-- The compact Levi test with the chosen ratio level. -/
def leviTest (U : OpenSubgroup Eˣ) : SchwartzBruhat ((B).Levi E) :=
  subgroupIndicator (leviLevel U) (leviLevel_compact U)

theorem translate_first {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) (t a b : Eˣ) :
    leftTranslate (diagLevi t 1) (leviTest U) (diagLevi a b) =
      if ν b.val = 1 ∧ a / b ∈ shell U t then 1 else 0 := by
  rw [leviTest, leftTranslate_apply, diagLevi_inv_mul, inv_one, one_mul,
    subgroupIndicator_apply, Set.indicator_apply, SetLike.mem_coe, mem_leviLevel_left hu, mul_div_assoc]
  apply ite_congr <;> intros <;> rfl

theorem translate_second {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) (t a b : Eˣ) :
    leftTranslate (diagLevi 1 t) (leviTest U) (diagLevi a b) =
      if ν a.val = 1 ∧ b / a ∈ shell U t then 1 else 0 := by
  rw [leviTest, leftTranslate_apply, diagLevi_inv_mul, inv_one, one_mul,
    subgroupIndicator_apply, Set.indicator_apply, SetLike.mem_coe, mem_leviLevel_right hu, mul_div_assoc]
  apply ite_congr <;> intros <;> rfl

/-- Decomposition into the two translates used in the trace. -/
theorem constantTerm_translates [MeasurableSpace (GeneralLinear 2 E)] [BorelSpace (GeneralLinear 2 E)]
    {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) {t : Eˣ} (hp : SmallShell (shell U t) t)
    {z : ℂ} {f : SchwartzBruhat (GeneralLinear 2 E)} (hf : TriangularValues (shell U t) z f)
    (hk : ∀ k ∈ standardMaximalCompact E 2, ∀ g, f (k⁻¹ * g * k) = f g) :
    normalizedParabolicConstantTerm E B f = ((factor t : ℂ) * z) •
      (leftTranslate (diagLevi t 1) (leviTest U) + leftTranslate (diagLevi 1 t) (leviTest U)) := by
  apply Hecke.TestFunction.ext
  intro m
  obtain ⟨a,b,rfl⟩ := diagLevi_surjective m
  rw [constantTerm_eq hp hf hk, ← translate_first hu, ← translate_second hu]
  rfl

end Langlands.Endoscopy.Classification.BinaryGL
