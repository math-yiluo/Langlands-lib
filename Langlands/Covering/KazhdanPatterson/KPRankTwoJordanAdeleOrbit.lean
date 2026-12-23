import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchLimit

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.JacquetLanglands
open GeneralLinear (scalar)
open Set
open scoped Classical CompactlySupported
open private splitShear_norm from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitSupport

variable (F : Type) [Field F] [NumberField F]
local notation "A" => Adeles F
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "K" => jordanCompact F
local notation "R" => kpTraceNormOneEmbedding F 2
local notation "S" => jordanSection F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : CompactSpace (↥K) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)

/-- The standard shear with an arbitrary adèlic coordinate. -/
def jordanAdeleShear (x : A) : N := ⟨splitShear x,splitShear_norm F x⟩
local notation "U" => jordanAdeleShear F

@[fun_prop] theorem continuous_jordanAdeleShear : Continuous (U) :=
  continuous_splitShear.subtype_mk _

theorem jordanAdeleShear_rational (b : F) :
    R (splitShear b) = U (Global.diagonal F b) := Subtype.ext (rational_splitShear F b)

theorem jordanAdeleShear_add (x y : A) : U (x+y) = U x * U y :=
  Subtype.ext (splitShear_mul x y).symm

theorem jordanAdeleShear_pow (n : ℕ) (x : A) : U x ^ n = U (n • x) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero]
    exact (mul_left_cancel (a := U 0) (by rw [mul_one,← jordanAdeleShear_add,zero_add]))
  | succ n ih => rw [pow_succ,ih,← jordanAdeleShear_add,succ_nsmul]

theorem jordanAdeleShear_conj (t : Ideles F) (x : A) :
    (S t).val⁻¹ * U x * (S t).val = U (t.val * x) := Subtype.ext (jordanSection_shear F t x)

/-- Parametrization of the Jordan orbit extended to all adèles, including zero. -/
def jordanAdeleOrbit (a : Fˣ) (p : A × (↥K)) : N :=
  p.2.val⁻¹ * (R (scalar a) * U p.1) * p.2.val
local notation "O" => jordanAdeleOrbit F

theorem continuous_jordanAdeleOrbit (a : Fˣ) : Continuous (O a) := by
  have h : Continuous (fun p : A × (↥K) => p.2.val) := continuous_subtype_val.comp continuous_snd
  exact (h.inv.mul (continuous_const.mul ((continuous_jordanAdeleShear F).comp continuous_fst))).mul h

theorem jordanAdeleOrbit_idele (a : Fˣ) (t : Ideles F) (k : K) :
    O a (t.val,k) = ((S t).val * k.val)⁻¹ * R (jordanElement a) * ((S t).val * k.val) := by
  have h : (S t).val⁻¹ * R (jordanElement a) * (S t).val = R (scalar a) * U t.val := by
    rw [jordanElement,map_mul,jordanAdeleShear_rational,map_one,← mul_assoc,
      (normOne_scalar_central a (S t).val⁻¹).symm.eq,mul_assoc,mul_assoc,
      ← mul_assoc (S t).val⁻¹,jordanAdeleShear_conj,mul_one]
  rw [jordanAdeleOrbit,← h,mul_inv_rev]
  simp only [mul_assoc]

private def jordanRecover (a : Fˣ) (p : (↥N) × (↥K)) : A × (↥K) :=
  (((R (scalar a))⁻¹ * (p.2.val * p.1 * p.2.val⁻¹)).val.val 0 1,p.2)

private theorem continuous_jordanRecover (a : Fˣ) : Continuous (jordanRecover F a) := by
  have h : Continuous (fun p : (↥N) × (↥K) => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hg : Continuous (fun p : (↥N) × (↥K) =>
      (R (scalar a))⁻¹ * (p.2.val * p.1 * p.2.val⁻¹)) :=
    continuous_const.mul ((h.mul continuous_fst).mul h.inv)
  exact ((Units.continuous_val.comp (continuous_subtype_val.comp hg)).matrix_elem 0 1).prodMk
    continuous_snd

theorem isCompact_preimage_jordanAdeleOrbit (a : Fˣ) {B : Set (↥N)} (hB : IsCompact B) :
    IsCompact (O a ⁻¹' B) := by
  refine ((hB.prod isCompact_univ).image (continuous_jordanRecover F a)).of_isClosed_subset
    (hB.isClosed.preimage (continuous_jordanAdeleOrbit F a)) ?_
  rintro ⟨x,k⟩ hx
  refine ⟨(O a (x,k),k),⟨hx,mem_univ _⟩,?_⟩
  simp only [jordanRecover,jordanAdeleOrbit,← mul_assoc,mul_inv_cancel,one_mul,
    mul_inv_cancel_right,inv_mul_cancel]
  rfl

/-- Any lift of this parametrization to a space with a continuous projection
pulls compactly supported tests back to compactly supported functions. -/
theorem hasCompactSupport_jordanAdeleOrbit {Y : Type*} [TopologicalSpace Y]
    {π : Y → N} (hπ : Continuous π) (a : Fˣ) {g : A × (↥K) → Y} (hg : ∀ x, π (g x) = O a x)
    {f : Y → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (fun x => f (g x)) := by
  refine (isCompact_preimage_jordanAdeleOrbit F a (hf.image hπ)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_
      ((hf.image hπ).isClosed.preimage (continuous_jordanAdeleOrbit F a)))
  exact fun x hx => ⟨g x,subset_tsupport f hx,hg x⟩

/-- Adèlic extension of the ordinary Jordan section test. -/
def ordinaryJordanAdeleTest (f : N → ℂ) (a : Fˣ) (p : A × (↥K)) : ℂ := f (O a p)

theorem ordinaryJordanAdeleTest_idele (f : N → ℂ) (a : Fˣ) (t : Ideles F) (k : K) :
    ordinaryJordanAdeleTest F f a (t.val,k) = jordanSectionTest (ordinaryJordanTest f a) (t,k) := by
  rw [ordinaryJordanAdeleTest,jordanAdeleOrbit_idele]
  rfl

theorem ordinaryJordanAdeleTest_continuous_compact (f : C_c(↥N, ℂ)) (a : Fˣ) :
    Continuous (ordinaryJordanAdeleTest F f a) ∧ HasCompactSupport (ordinaryJordanAdeleTest F f a) :=
  ⟨f.continuous.comp (continuous_jordanAdeleOrbit F a),
    hasCompactSupport_jordanAdeleOrbit F continuous_id a (g := O a) (fun _ => rfl)
      f.hasCompactSupport⟩

end Langlands.KazhdanPatterson.RankTwoMoments
