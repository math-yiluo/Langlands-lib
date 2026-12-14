import Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransfer
import Langlands.BaseChange.CyclicInductionRegularDensity

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Nonsplit
open Filter QuotientIntegration TraceFormula BaseChange
open scoped _root_.Topology
variable {F : Type} [Field F]
local notation "Mat" => Matrix (Fin 2) (Fin 2) F
local notation "GL" => GeneralLinear 2 F
local notation "P" => F × Fˣ

open Classical in
def unit (x : F) : Fˣ := if h : x ≠ 0 then Units.mk0 x h else 1

theorem unit_val {x : F} (h : x ≠ 0) : (unit x : F) = x := by simp [unit,h]

open Classical in
def asGL (X : Mat) : GL := if h : IsUnit X then h.unit else 1

theorem val_asGL {X : Mat} (h : X.det ≠ 0) : (asGL X).val = X := by
  have hu := (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr h)
  simp [asGL,hu]

def companion (q : F × F) : GL := asGL !![q.1, 1; q.2, q.1]

theorem val_companion {q : F × F} (h : q.1^2 - q.2 ≠ 0) :
    (companion q).val = !![q.1, 1; q.2, q.1] :=
  val_asGL (by simpa [Matrix.det_fin_two, sq] using h)

def rep (z : P) : GL := asGL !![↑(z.2⁻¹), 0; z.1, 1]

theorem val_rep (z : P) : (rep z).val = !![↑(z.2⁻¹), 0; z.1, 1] :=
  val_asGL (by simp [Matrix.det_fin_two])

theorem rep_inv (z : P) : ((rep z)⁻¹).val = !![↑z.2, 0; -z.1*z.2, 1] := by
  apply left_inv_eq_right_inv (Units.inv_val (rep z))
  rw [val_rep]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def mat (q : F × F) (z : P) : Mat :=
  !![q.1 + z.1*z.2, ↑z.2; q.2*↑(z.2⁻¹) - z.1^2*z.2, q.1 - z.1*z.2]

theorem val_orbit {q : F × F} (h : q.1^2 - q.2 ≠ 0) (z : P) :
    ((rep z)⁻¹ * companion q * rep z).val = mat q z := by
  rw [Units.val_mul, Units.val_mul, rep_inv, val_companion h, val_rep]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two,
    Units.val_inv_eq_inv_val] <;> field_simp <;> ring

def coord (x : GL) : P := ((x.val 0 0 - (kpRankTwoParameters x).1) / x.val 0 1, unit (x.val 0 1))

variable [CharZero F]

theorem param_companion {q : F × F} (h : q.1^2 - q.2 ≠ 0) :
    kpRankTwoParameters (companion q) = q := by
  ext <;> simp [kpRankTwoParameters, val_companion h, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

omit [CharZero F] in
theorem param_conj (x g : GL) : kpRankTwoParameters (g⁻¹*x*g) = kpRankTwoParameters x := by
  have ht : (g⁻¹*x*g).val.trace = x.val.trace := by
    rw [Units.val_mul, Matrix.trace_mul_comm, Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hd : (g⁻¹*x*g).val.det = x.val.det := by
    change (↑(Matrix.GeneralLinearGroup.det (g⁻¹*x*g)) : F) = ↑(Matrix.GeneralLinearGroup.det x)
    simp [mul_comm]
  simp only [kpRankTwoParameters, ht, hd]

theorem coord_orbit {q : F × F} (h : q.1^2 - q.2 ≠ 0) (z : P) :
    coord ((rep z)⁻¹ * companion q * rep z) = z := by
  unfold coord
  rw [param_conj, param_companion h, val_orbit h]
  ext <;> simp [mat, unit_val]

theorem entry_eq (x : GL) {q : F × F} (hx : kpRankTwoParameters x = q) :
    x.val 1 1 = 2*q.1 - x.val 0 0 ∧ q.2 = (x.val 0 0 - q.1)^2 + x.val 0 1 * x.val 1 0 := by
  have h := congrArg Prod.fst hx
  simp [kpRankTwoParameters, Matrix.trace_fin_two] at h
  have h' : x.val 1 1 = 2*q.1 - x.val 0 0 := by linear_combination 2*h
  refine ⟨h', ?_⟩
  have hd : q.1^2 - x.val.det = q.2 := by rw [← hx]; rfl
  rw [← hd, Matrix.det_fin_two, h']
  ring

theorem upper_ne (x : GL) {q : F × F} (hx : kpRankTwoParameters x = q)
    (hd : ¬ IsSquare q.2) : x.val 0 1 ≠ 0 := by
  intro h
  exact hd ⟨x.val 0 0 - q.1, by rw [(entry_eq x hx).2,h,zero_mul,add_zero,sq]⟩

theorem orbit_coord (x : GL) {q : F × F} (hx : kpRankTwoParameters x = q)
    (h : q.1^2 - q.2 ≠ 0) (hv : x.val 0 1 ≠ 0) :
    (rep (coord x))⁻¹ * companion q * rep (coord x) = x := by
  obtain ⟨h1,h2⟩ := entry_eq x hx
  apply Units.ext
  rw [val_orbit h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,coord,hx,Units.val_inv_eq_inv_val,unit_val hv,h1]
    <;> try rw [h2]
  all_goals field_simp
  all_goals ring

section
omit [CharZero F]
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem continuous_param : Continuous (kpRankTwoParameters (F := F)) := by
  unfold kpRankTwoParameters
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
  fun_prop

theorem continuous_unit {x : F} (h : x ≠ 0) : ContinuousAt unit x := by
  rw [ContinuousAt, Units.isEmbedding_val₀.tendsto_nhds_iff]
  simp only [Function.comp_def,unit_val h]
  exact tendsto_id.congr' ((eventually_ne_nhds h).mono fun _ hy => (unit_val hy).symm)

theorem continuous_coord {x : GL} (h : x.val 0 1 ≠ 0) : ContinuousAt coord x := by
  have hv : Continuous (fun y : GL => y.val 0 1) := by fun_prop
  have h0 : Continuous (fun y : GL => y.val 0 0) := by fun_prop
  exact ContinuousAt.prodMk ((h0.sub continuous_param.fst).continuousAt.div hv.continuousAt h)
    ((continuous_unit h).comp (f := fun y : GL => y.val 0 1) hv.continuousAt)

theorem continuous_rep : Continuous (rep (F := F)) := by
  apply (isEmbedding_generalLinear_val 2).continuous_iff.mpr
  simp only [Function.comp_def,val_rep]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := exact fun z => z.2.ne_zero)

theorem continuous_companion {q : F × F} (h : q.1^2 - q.2 ≠ 0) : ContinuousAt companion q := by
  rw [ContinuousAt, (isEmbedding_generalLinear_val 2).tendsto_nhds_iff, val_companion h]
  have hc : Continuous (fun p : F × F => (!![p.1, 1; p.2, p.1] : Mat)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  refine (hc.tendsto _).congr' ?_
  filter_upwards [((continuous_fst.pow 2).sub continuous_snd).continuousAt.eventually_ne h]
    with p hp using (val_companion hp).symm

end
omit [CharZero F] in
theorem nonsq_det {q : F × F} (hd : ¬ IsSquare q.2) : q.1^2 - q.2 ≠ 0 :=
  sub_ne_zero.mpr fun h => hd ⟨q.1, by rw [← h,sq]⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
abbrev Space (q : F × F) := LeftQuotient (glCentralizer (companion q))

def orbit (q : F × F) : Space q → GL :=
  twistedOrbitFunction (MonoidHom.id _) (companion q) id

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem orbit_param {q : F × F} (hd : ¬ IsSquare q.2) (a : Space q) :
    kpRankTwoParameters (orbit q a) = q := by
  induction a using Quotient.inductionOn with
  | h x => exact (param_conj _ x).trans (param_companion (nonsq_det hd))

def chart (q : F × F) (hd : ¬ IsSquare q.2) : Space q ≃ₜ P where
  toFun := coord ∘ orbit q
  invFun z := leftQuotientMap _ (rep z)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h x =>
      let y := rep (coord (x⁻¹ * companion q * x))
      have hp := (param_conj (companion q) x).trans (param_companion (nonsq_det hd))
      have hy : y⁻¹ * companion q * y = x⁻¹ * companion q * x :=
        orbit_coord _ hp (nonsq_det hd) (upper_ne _ hp hd)
      apply Quotient.sound
      change QuotientGroup.rightRel (glCentralizer (companion q)) y x
      rw [QuotientGroup.rightRel_apply]
      change (x * y⁻¹)⁻¹ * companion q * (x * y⁻¹) = companion q
      rw [show (x * y⁻¹)⁻¹ * companion q * (x * y⁻¹) = y * (x⁻¹ * companion q * x) * y⁻¹ by group,
        ← hy]
      group
  right_inv := coord_orbit (nonsq_det hd)
  continuous_toFun := by
    have ho : Continuous (orbit q) :=
      (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
        ((continuous_inv.mul continuous_const).mul continuous_id)
    exact continuous_iff_continuousAt.mpr fun a =>
      (continuous_coord (upper_ne _ (orbit_param hd a) hd)).comp ho.continuousAt
  continuous_invFun := (leftQuotient_isOpenQuotientMap _).continuous.comp continuous_rep

end Langlands.KazhdanPatterson.Nonsplit
