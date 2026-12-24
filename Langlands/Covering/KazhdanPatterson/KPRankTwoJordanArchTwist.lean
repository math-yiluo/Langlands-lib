import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTwistedLimit
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues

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
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "σ" => C.rationalLift
local notation "P" => kpNumberFieldAdelicProjection D
open NormalizedTwoCocycle.Extension (inl projection)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => AdelicGL K 2
local notation "T" => rootsOfUnity n K
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open GeneralLinear (determinant)
open scoped _root_.Matrix
open private placeEval map_kpNumberFieldAdelicProjection from
  Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof
open private det_diagonal from Langlands.Covering.KazhdanPatterson.KPRankTwoJordanIdeleTwist
open NormalizedTwoCocycle.Extension (inl_mul_sectionMap sectionMap)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles K)
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "p" => Matrix.GeneralLinearGroup.map
variable (w : InfinitePlace K)
local notation "j" => infiniteIdeleInclusion K w
local notation "L" => InfiniteCompletion K w

/-- Restriction of the Jordan multiplier to the chosen archimedean factor. -/
def jordanArchTwist (a : Kˣ) : Lˣ →* ℂ := (jordanIdeleTwist C a).comp (j).toMonoidHom

private theorem eval_arch_ne (z : Lˣ) {v : V} (hv : v ≠ Sum.inr w) :
    placeEval v (j z).val = 1 := by
  cases v with
  | inl v => exact map_one (placeEval (K := K) (Sum.inl v))
  | inr u =>
    change Pi.mulSingle w z.val u = 1
    exact Pi.mulSingle_eq_of_ne (fun h => hv (congrArg Sum.inr h)) _

private theorem local_diag_ne (z : Lˣ) {v : V} (hv : v ≠ Sum.inr w) :
    p (placeEval v) (δ ![1,j z]) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [Matrix.GeneralLinearGroup.map_apply,diagonalMatrixUnits_val]
  fin_cases a <;> fin_cases b <;>
    simp [eval_arch_ne w z hv]

private theorem local_lift_power {v : V} (x : ((D).localCocycle v).Extension)
    {b : (F v)ˣ} (hx : x.right = scalar (b ^ n)) :
    x ∈ Subgroup.center ((D).localCocycle v).Extension := by
  let s := (D).localCocycle v
  have hA (z : T) : z ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
  have hh : sectionMap s x.right = scalarPowerLift s n b := by rw [hx]; rfl
  exact (inl_mul_sectionMap s x) ▸ Subgroup.mul_mem _ (s.inl_mem_center x.left)
    (hh.symm ▸ scalarPowerLift_mem_center s n hA b)

/-- A local power scalar has trivial Jordan multiplier at this place. -/
theorem jordanArchTwist_of_power {a : Kˣ} {b : Lˣ}
    (ha : b ^ n = infiniteIdeleProjection K w (diagonalUnits K a)) (z : Lˣ) :
    jordanArchTwist C w a z = 1 := by
  change jordanIdeleTwist C a (j z) = 1
  rw [jordanIdeleTwist_eq_one_iff]
  let g := δ ![1,j z]
  have hg : determinant g = j z := by simp [g,det_diagonal]
  have he : jordanIdeleSymbol C a (j z) = jordanScalarSymbol C a g :=
    hg ▸ (jordanScalarSymbol_det C a g).symm
  rw [he]
  obtain ⟨y,hy⟩ := kpNumberFieldAdelicProjection_surjective D g
  rw [← hy,jordanScalarSymbol_eq_one_iff]
  obtain ⟨xl,hx⟩ := (D).coverMap_surjective (σ (scalar a))
  obtain ⟨yl,rfl⟩ := (D).coverMap_surjective y
  rw [← hx]
  change (D).coverMap xl * (D).coverMap yl = (D).coverMap yl * (D).coverMap xl
  rw [← map_mul,← map_mul]
  apply congrArg (D).coverMap
  apply RestrictedProduct.ext
  intro v
  change xl v * yl v = yl v * xl v
  by_cases hv : v = Sum.inr w
  · subst v
    have hvx : (xl (Sum.inr w)).right = scalar (b ^ n) := by
      rw [← (D).coverMap_right_apply, ← map_kpNumberFieldAdelicProjection D _ (Sum.inr w),
        hx,hσ,AdelicGL.rational,scalar,Matrix.GeneralLinearGroup.map_scalar,
        Matrix.GeneralLinearGroup.map_scalar,ha]
      rfl
    exact (Subgroup.mem_center_iff.mp (local_lift_power C _ hvx) _).symm
  · have hvy : (yl v).right = 1 := by
      rw [← (D).coverMap_right_apply,← map_kpNumberFieldAdelicProjection D _ v,hy]
      exact local_diag_ne w z hv
    exact Subgroup.mem_center_iff.mp (((D).localCocycle v).ker_projection_le_center hvy) _

end Langlands.KazhdanPatterson.RankTwoMoments
