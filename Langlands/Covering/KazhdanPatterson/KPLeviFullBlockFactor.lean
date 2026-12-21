import Langlands.Covering.KazhdanPatterson.KPLeviBlockCorrection
import Langlands.Covering.KazhdanPatterson.KPLeviSeparateParameter

/-! # Each higher-rank covered block generates with its centralizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear KTheory Global Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl)
open scoped commutatorElement
open private placeEval map_kpNumberFieldAdelicProjection map_blockShapeSingleEmbedding from
  Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof
open private FiniteScalarDecomposition.commute_of_defect_eq from
  Langlands.Covering.KazhdanPatterson.KPLeviScalarReturns
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "V" => coveredLevi P B
local notation "G" => coveredBlock P B
local notation "p" => coveredBlockProjection P B
local notation "κ" => coveredLeviCoefficient P B (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum)

/-- Choose a lift in the target block of the correcting scalar idele. -/
def blockCommutatorLift (i j : Fin B.length) (x : (G) j) : (G) i :=
  (C.surjective_coveredBlockProjection B i
    (scalar (determinant (p j x) ^ blockCommutatorExponent n (B.size i) c))).choose

theorem blockCommutatorLift_projection (i j : Fin B.length) (x : (G) j) :
    p i (C.blockCommutatorLift B i j x) =
      scalar (determinant (p j x) ^ blockCommutatorExponent n (B.size i) c) :=
  (C.surjective_coveredBlockProjection B i _).choose_spec

/-- Comparing commutators in the restricted product is enough, since the
commutator equality at each place holds for arbitrary lifts. -/
theorem commute_blockCommutatorLift (hr : 0 < r) {i j : Fin B.length} (hji : j ≠ i)
    (hc : Int.gcd (n : ℤ) ((B.size i : ℤ) * (1+2*c) - 1) = 1)
    (x : (G) j) (y : (G) i) :
    Commute ((C.blockCommutatorLift B i j x).val⁻¹ * x.val) y.val := by
  let z := C.blockCommutatorLift B i j x
  obtain ⟨xl,hx⟩ := C.datum.coverMap_surjective x.val.val
  obtain ⟨yl,hy⟩ := C.datum.coverMap_surjective y.val.val
  obtain ⟨zl,hz⟩ := C.datum.coverMap_surjective z.val.val
  apply FiniteScalarDecomposition.commute_of_defect_eq
  apply Subtype.ext
  change ⁅x.val.val,y.val.val⁆ = ⁅z.val.val,y.val.val⁆
  rw [← hx,← hy,← hz,← map_commutatorElement,← map_commutatorElement]
  apply congrArg C.datum.coverMap
  apply RestrictedProduct.ext
  intro v
  let f := Matrix.GeneralLinearGroup.map (n := Fin (B.size j)) (placeEval v)
  let g := Matrix.GeneralLinearGroup.map (n := Fin (B.size i)) (placeEval v)
  refine C.place_block_correction v B (fun k => C.inRank (B.size k)) hr hji hc
    (f (p j x)) (g (p i y)) (xl v) (zl v) (yl v) ?_ ?_ ?_
  · rw [← C.datum.coverMap_right_apply, hx, ← map_kpNumberFieldAdelicProjection C.datum _ v,
      ← blockShapeSingleEmbedding_coveredBlockProjection x, map_blockShapeSingleEmbedding]
  · rw [← C.datum.coverMap_right_apply, hz, ← map_kpNumberFieldAdelicProjection C.datum _ v,
      ← blockShapeSingleEmbedding_coveredBlockProjection z, map_blockShapeSingleEmbedding]
    unfold z f
    rw [blockCommutatorLift_projection,scalar,Matrix.GeneralLinearGroup.map_scalar,
      Matrix.GeneralLinearGroup.map_det,map_zpow]
  · rw [← C.datum.coverMap_right_apply, hy, ← map_kpNumberFieldAdelicProjection C.datum _ v,
      ← blockShapeSingleEmbedding_coveredBlockProjection y, map_blockShapeSingleEmbedding]

/-- One covered block and its centralizer generate the whole covered Levi
when the scalar commutator exponent for that block is prime to the degree. -/
theorem fullBlockFactor (hr : 0 < r) (i : Fin B.length)
    (hc : Int.gcd (n : ℤ) ((B.size i : ℤ) * (1+2*c) - 1) = 1) :
    IsCentralizerFactor ((G) i).subtype := by
  let Z := Subgroup.centralizer ((G) i : Set V)
  let α : Z × ((G) i) →* V := MonoidHom.noncommCoprod Z.subtype ((G) i).subtype
    (fun z x => (Subgroup.mem_centralizer_iff.mp z.property _ x.property).symm)
  have hall (j : Fin B.length) (x : (G) j) : x.val ∈ α.range := by
    by_cases hji : j = i
    · subst j
      exact ⟨(1,x),one_mul _⟩
    let z := C.blockCommutatorLift B i j x
    have hz : z.val⁻¹ * x.val ∈ Z := Subgroup.mem_centralizer_iff.mpr fun y hy =>
      (C.commute_blockCommutatorLift B hr hji hc x ⟨y,hy⟩).symm.eq
    exact ⟨(⟨_,hz⟩,z),(C.commute_blockCommutatorLift B hr hji hc x z).eq.trans
      (mul_inv_cancel_left _ _)⟩
  intro m
  let φ := coveredLeviCoordinates P B
  choose u hu using fun j => C.surjective_coveredBlockProjection B j (φ m j)
  let x := blockOrderedProduct (fun j => (u j).val)
  have hx : x ∈ α.range := blockOrderedProduct_mem fun j => hall j (u j)
  have he : φ x = φ m := by
    unfold x
    rw [map_blockOrderedProduct]
    exact (show blockOrderedProduct (fun j => φ (u j).val) = _ by
      simp only [φ, coveredLeviCoordinates_coveredBlock, hu, blockOrderedProduct_single])
  obtain ⟨a,ha⟩ := C.exists_coefficient_of_coveredLeviCoordinates_eq_one B (x⁻¹ * m)
    (show φ (x⁻¹ * m) = 1 by rw [map_mul, map_inv, he, inv_mul_cancel])
  have hκ : κ a ∈ α.range := hall i
    (coveredBlockCoefficient P B (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum) i a)
  rw [ha] at hκ
  have hm := α.range.mul_mem hx hκ
  rw [mul_inv_cancel_left] at hm
  obtain ⟨⟨z,y⟩,h⟩ := hm
  exact ⟨z.val,fun t => (Subgroup.mem_centralizer_iff.mp z.property _ t.property).symm,y,h.symm⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
