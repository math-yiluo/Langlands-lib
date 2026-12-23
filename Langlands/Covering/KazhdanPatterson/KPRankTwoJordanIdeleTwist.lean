import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanScalarSymbol

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
open GeneralLinear (scalar)
open scoped commutatorElement
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "N" => AdelicGL.determinantNormOne K 2
local notation "X" => AdelicGL K 2
local notation "T" => rootsOfUnity n K
open Langlands.Global.NormOneIdeleClass
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open GeneralLinear (determinant)
open scoped _root_.Matrix
local notation "S" => jordanSection K
local notation "B" => jordanScalarSymbol C
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles K)
local notation "v" => IdeleAbsoluteValue.full K
local notation "I" => normOneIdeles K

/-- The coefficient character of the ratio section for the rational scalar `a`. -/
def jordanIdeleSymbol (a : Kˣ) : Ideles K →* T :=
  (B a).comp ((N).subtype.comp ((jordanBorel K).subtype.comp S))
local notation "b" => jordanIdeleSymbol C

private theorem splitIdele_zero : splitIdele K 0 = 1 := by
  apply mul_left_cancel (a := splitIdele K 0)
  rw [← splitIdele_add,add_zero,mul_one]

theorem splitIdele_isPower (n : ℕ) [NeZero n] (s : ℝ) :
    ∃ u : Ideles K, splitIdele K s = u ^ n := by
  have h (m : ℕ) (x : ℝ) : splitIdele K ((m : ℝ)*x) = splitIdele K x ^ m := by
    induction m with
    | zero => rw [Nat.cast_zero,zero_mul,splitIdele_zero,pow_zero]
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,splitIdele_add,ih,pow_succ]
  exact ⟨splitIdele K (s / n),by rw [← h,mul_div_cancel₀ _ (NeZero.ne _)]⟩

private theorem det_diagonal (d : Fin 2 → Ideles K) : determinant (δ d) = d 0 * d 1 := by
  apply Units.ext
  simp [determinant,Matrix.GeneralLinearGroup.val_det_apply,diagonalMatrixUnits_val,
    Matrix.det_diagonal,Fin.prod_univ_two]

theorem jordanScalarSymbol_det (a : Kˣ) (g : X) : B a g = b a (determinant g) := by
  let t := determinant g
  obtain ⟨u,hu⟩ := splitIdele_isPower (K := K) n (-(splitLog K t) / 2)
  have h : determinant ((S t).val.val * g⁻¹) = (u*u)^n := by
    rw [map_mul,map_inv]
    change determinant (δ (jordanDiagonal K t)) * t⁻¹ = _
    rw [det_diagonal]
    simp only [jordanDiagonal, Matrix.cons_val_zero,Matrix.cons_val_one,hu,mul_pow]
    group
  have he := jordanScalarSymbol_det_power C a h
  rw [map_mul,map_inv,mul_inv_eq_one] at he
  exact he.symm

theorem jordanIdeleSymbol_rational (a x : Kˣ) : b a (diagonalUnits K x) = 1 := by
  let g := diagonalMatrixUnits K ![(1 : Kˣ),x]
  have h : determinant (AdelicGL.rational K 2 g) = diagonalUnits K x := by
    unfold g
    rw [rational_diagonalMatrixUnits,det_diagonal]
    simp
  rw [← h,← jordanScalarSymbol_det,jordanScalarSymbol_rational]

theorem jordanIdeleSymbol_pow (a : Kˣ) (t : Ideles K) : b a t ^ n = 1 :=
  Subtype.ext (b a t).property

theorem jordanIdeleSymbol_split (a : Kˣ) (s : ℝ) : b a (splitIdele K s) = 1 := by
  obtain ⟨u,hu⟩ := splitIdele_isPower (K := K) n s
  rw [hu,map_pow,jordanIdeleSymbol_pow]

/-- The multiplier on anti-genuine tests under the idèle section. -/
def jordanIdeleTwist (a : Kˣ) : Ideles K →* ℂ :=
  (Units.coeHom ℂ).comp ((C.ε.val.comp (b a))⁻¹)
local notation "χ" => jordanIdeleTwist C

theorem continuous_jordanIdeleTwist (a : Kˣ) : Continuous (χ a) :=
  (continuous_jordanScalarSymbol C (fun z => ((C.ε.val z)⁻¹ : ℂˣ).val) a).comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_jordanSection K)))

theorem norm_jordanIdeleTwist (a : Kˣ) (t : Ideles K) : ‖χ a t‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (NeZero.ne _)
  change ((Units.coeHom ℂ) (C.ε.val (b a t))⁻¹)^n = _
  rw [← map_pow, inv_pow,← map_pow,jordanIdeleSymbol_pow,map_one,inv_one,map_one]

theorem jordanIdeleTwist_eq_one_iff (a : Kˣ) (t : Ideles K) : χ a t = 1 ↔ b a t = 1 := by
  change ((C.ε.val (b a t))⁻¹ : ℂˣ).val = 1 ↔ _
  have h (z : ℂˣ) : z.val = 1 ↔ z = 1 := ⟨fun e => Units.ext e, fun hz => by rw [hz]; rfl⟩
  rw [h,inv_eq_one,map_eq_one_iff _ C.ε.property]

theorem jordanIdeleTwist_rational (a x : Kˣ) : χ a (diagonalUnits K x) = 1 :=
  (jordanIdeleTwist_eq_one_iff C a _).mpr (jordanIdeleSymbol_rational C a x)

theorem jordanIdeleTwist_split (a : Kˣ) (s : ℝ) : χ a (splitIdele K s) = 1 :=
  (jordanIdeleTwist_eq_one_iff C a _).mpr (jordanIdeleSymbol_split C a s)

theorem jordanIdeleTwist_power (x : Kˣ) (t : Ideles K) : χ (x^n) t = 1 :=
  (jordanIdeleTwist_eq_one_iff C _ _).mpr
    ((jordanScalarSymbol_trivial_iff C _).mpr ⟨x,rfl⟩ (S t).val.val)

theorem jordanIdeleTwist_nonpower {a : Kˣ} (ha : ¬ ∃ x : Kˣ, x ^ n = a) :
    ∃ u : I, χ a u.val ≠ 1 := by
  by_contra! h
  apply ha
  apply (jordanScalarSymbol_trivial_iff C a).mp
  intro g
  rw [jordanScalarSymbol_det,← jordanIdeleTwist_eq_one_iff]
  let t := determinant g
  let s := -(splitLog K t)
  have hu : splitIdele K s * t ∈ I := by
    have he : splitLog K (splitIdele K s * t) = 0 := by rw [splitLog_mul,splitLog_splitIdele,neg_add_cancel]
    apply Units.ext
    apply NNReal.eq
    change ((v (splitIdele K s * t) : ℝ≥0) : ℝ) = 1
    rw [← Real.exp_log (IdeleAbsoluteValue.full_pos K _)]
    exact (congrArg Real.exp he).trans Real.exp_zero
  have hh := h ⟨_,hu⟩
  change χ a (splitIdele K s * t) = 1 at hh
  rwa [map_mul,jordanIdeleTwist_split,one_mul] at hh

end Langlands.KazhdanPatterson.RankTwoMoments
