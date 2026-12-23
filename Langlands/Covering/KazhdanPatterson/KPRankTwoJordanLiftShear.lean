import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanAdeleOrbit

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

section Lift
variable {G H : Type*} [Group G] [Group H] (p : G →* H) (hs : Function.Surjective p) (n : ℕ)

/-- The power of a lift, used when the central kernel has exponent dividing `n`. -/
def jordanLiftPow (x : H) : G := (Function.surjInv hs x) ^ n

theorem projection_jordanLiftPow (x : H) : p (jordanLiftPow p hs n x) = x ^ n := by
  rw [jordanLiftPow,map_pow,Function.surjInv_eq hs]

variable {p n} (hz : p.ker ≤ Subgroup.center G) (hn : ∀ z ∈ p.ker, z ^ n = 1)
include hz hn

theorem jordanLiftPow_mk (x : G) : jordanLiftPow p hs n (p x) = x ^ n := by
  let y := Function.surjInv hs (p x)
  have h : y * x⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv]
    exact mul_inv_eq_one.mpr (Function.surjInv_eq hs _)
  have e : Commute (y * x⁻¹) x := (Subgroup.mem_center_iff.mp (hz h) x).symm
  change y ^ n = x ^ n
  simpa only [mul_assoc,inv_mul_cancel,mul_one,
    hn _ h,one_mul] using e.mul_pow n

theorem continuous_jordanLiftPow [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] (ho : IsOpenQuotientMap p) : Continuous (jordanLiftPow p hs n) := by
  rw [ho.isQuotientMap.continuous_iff]
  exact (continuous_id.pow n).congr fun g => (jordanLiftPow_mk hs hz hn g).symm

theorem jordanLiftPow_conj (a : G) (x : H) :
    a⁻¹ * jordanLiftPow p hs n x * a = jordanLiftPow p hs n ((p a)⁻¹ * x * p a) := by
  obtain ⟨y,rfl⟩ := hs x
  rw [← map_inv,← map_mul,← map_mul,jordanLiftPow_mk hs hz hn,jordanLiftPow_mk hs hz hn]
  simpa only [inv_inv] using (conj_pow (a := a⁻¹) (b := y) (i := n)).symm

theorem jordanLiftPow_commute (x : H) (a : G) (h : Commute x (p a)) :
    Commute (jordanLiftPow p hs n x) a := by
  have he := jordanLiftPow_conj hs hz hn a x
  rw [mul_assoc (p a)⁻¹, h.eq, inv_mul_cancel_left] at he
  exact (inv_mul_eq_iff_eq_mul.mp (show a⁻¹ * (jordanLiftPow p hs n x * a) =
    jordanLiftPow p hs n x by rw [← mul_assoc]; exact he))

omit hn in
theorem continuous_liftedConjugate_prod [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] (ho : IsOpenQuotientMap p) :
    Continuous (fun t : G × H => liftedConjugate p hs t.1 t.2) := by
  rw [(IsOpenQuotientMap.id.prodMap ho).isQuotientMap.continuous_iff]
  exact ((continuous_snd.inv.mul continuous_fst).mul continuous_snd).congr
    fun t => (liftedConjugate_mk hs hz t.1 t.2).symm
end Lift

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K 2
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "τ" => (q).comp σ
local notation "A" => Adeles K
local notation "U" => jordanAdeleShear K
local notation "d" => Global.diagonal K (n : K)⁻¹
local notation "L" => jordanLiftPow p (hop).surjective n

/-- The canonical shear in the cover modulo the split centre. -/
def jordanLiftShear (x : A) : M := L (U (d * x))
local notation "W" => jordanLiftShear C

theorem continuous_jordanLiftShear : Continuous (W) :=
  (continuous_jordanLiftPow (hop).surjective C.periodProjection_central
    (periodProjection_ker_pow C) hop).comp
      ((continuous_jordanAdeleShear K).comp (continuous_const.mul continuous_id))

theorem projection_jordanLiftShear (x : A) : p (W x) = U x := by
  rw [jordanLiftShear,projection_jordanLiftPow,jordanAdeleShear_pow,nsmul_eq_mul,
    ← mul_assoc,← map_natCast (Global.diagonal K),← map_mul,mul_inv_cancel₀ (NeZero.ne _),
    map_one,one_mul]

theorem jordanLiftShear_rational (b : K) : W (Global.diagonal K b) = τ (splitShear b) := by
  rw [jordanLiftShear,← map_mul,← jordanAdeleShear_rational,← coverRational_projection C,
    jordanLiftPow_mk _ C.periodProjection_central (periodProjection_ker_pow C),← map_pow]
  apply congrArg (τ)
  apply kpTraceNormOneEmbedding_injective
  rw [map_pow,jordanAdeleShear_rational,jordanAdeleShear_rational,jordanAdeleShear_pow,
    ← map_nsmul, nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (NeZero.ne _),one_mul]

theorem jordanLiftShear_conj (t : Ideles K) (a : M) (ha : p a = (jordanSection K t).val)
    (x : A) : a⁻¹ * W x * a = W (t.val * x) := by
  rw [jordanLiftShear,jordanLiftShear,jordanLiftPow_conj _ C.periodProjection_central
    (periodProjection_ker_pow C),ha,jordanAdeleShear_conj,mul_left_comm t.val]

theorem jordanLiftShear_commute (x : A) (a : M) (h : ∀ y, Commute (U y) (p a)) :
    Commute (W x) a :=
  jordanLiftPow_commute _ C.periodProjection_central (periodProjection_ker_pow C) _ _ (h _)

theorem jordanLiftShear_add (x y : A) : W (x+y) = W x * W y := by
  have e (a : A) : W a = W (d * a) ^ n := by
    exact (show L (U (d * a)) = _ by
      rw [← projection_jordanLiftShear C (d * a),jordanLiftPow_mk _ C.periodProjection_central
        (periodProjection_ker_pow C)])
  have h : Commute (W (d*x)) (W (d*y)) := by
    apply jordanLiftShear_commute
    intro z
    rw [projection_jordanLiftShear]
    show U z * U (d*y) = U (d*y) * U z
    rw [← jordanAdeleShear_add,← jordanAdeleShear_add,add_comm]
  rw [e x,e y,← h.mul_pow, jordanLiftShear,mul_add,jordanAdeleShear_add,
    ← projection_jordanLiftShear C (d*x),← projection_jordanLiftShear C (d*y),← map_mul,
    jordanLiftPow_mk _ C.periodProjection_central (periodProjection_ker_pow C)]

end Langlands.KazhdanPatterson.RankTwoMoments
