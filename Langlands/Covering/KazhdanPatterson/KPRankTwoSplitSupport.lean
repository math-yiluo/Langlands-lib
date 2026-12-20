import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitIdeleTorus
import Langlands.Global.AdelicGLCompactIwasawa
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Global.LeftCosetSpace

noncomputable section
open Set
open scoped Matrix Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.PrimitiveAdelicHeight Langlands.TraceFormula
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.QuotientIntegration
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)

section Shear
variable {R : Type*} [CommRing R]

/-- The upper unipotent coordinate in the split orbit. -/
def splitShear (x : R) : GeneralLinear 2 R where
  val := !![1,x;0,1]
  inv := !![1,-x;0,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem continuous_splitShear [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (splitShear (R := R)) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [splitShear, continuous_const, continuous_neg]
  exact continuous_id

private theorem triangular_decomposition (b : GeneralLinear 2 R)
    (hb : b.val.IsUpperTriangular) :
    ∃ d : Fin 2 → Rˣ, ∃ t : R, b = diagonalMatrixUnits R d * splitShear t := by
  let d := diagonalUnit b hb
  refine ⟨d, ((d 0)⁻¹ : Rˣ).val * b.val 0 1, ?_⟩
  have h10 : b.val 1 0 = 0 := hb (by decide)
  apply Units.ext
  rw [Units.val_mul, diagonalMatrixUnits_val]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [splitShear, h10, ← mul_assoc, Units.mul_inv] <;> rfl

private theorem splitShear_conj_entry (u : Fin 2 → Rˣ) (t : R) :
    ((splitShear t)⁻¹ * diagonalMatrixUnits R u * splitShear t).val 0 1 =
      ((u 0 : R) - (u 1 : R)) * t := by
  rw [Units.val_mul, Units.val_mul, diagonalMatrixUnits_val, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Fin.sum_univ_two, splitShear]
  ring
end Shear

variable (F : Type) [Field F] [NumberField F]
local notation "G" => AdelicGL F 2
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "K" => standardCompact F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "a" => rationalDiagonal F

private theorem splitShear_norm (t : Adeles F) : determinantNorm F 2 (splitShear t) = 1 := by
  have he : Matrix.GeneralLinearGroup.det (splitShear t) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, splitShear]
  change IdeleAbsoluteValue.full F (Matrix.GeneralLinearGroup.det (splitShear t)) = 1
  rw [he, map_one]

theorem exists_diagonal_shear (g : N) :
    ∃ z : Z, ∃ t : Adeles F, ∃ k ∈ K, g.val = z.val.val * (splitShear t * k) := by
  obtain ⟨b,k,hg,hb,hk⟩ := exists_isStandardIwasawaFactorization F 2 g.val
  obtain ⟨d,t,hd⟩ := triangular_decomposition b hb
  rw [hd, mul_assoc] at hg
  have hz : δ d ∈ N := by
    have h : determinantNorm F 2 g.val = 1 := g.property
    rw [hg, map_mul, map_mul, splitShear_norm,
      continuousMonoidHom_eq_one_on_compactSubgroup _ (K) (isCompact_standardCompact F 2) hk,
      one_mul, mul_one] at h
    exact h
  exact ⟨⟨⟨_,hz⟩,d,rfl⟩,t,k,hk,hg⟩

private theorem recover_shear (s : Fin 2 → Fˣ) (hs : Function.Injective s) (t : Adeles F) :
    diagonal F (((s 0 : F) - (s 1 : F))⁻¹) *
      ((splitShear t)⁻¹ * (a s).val.val * splitShear t).val 0 1 = t := by
  have hn : (s 0 : F) - (s 1 : F) ≠ 0 := sub_ne_zero.mpr fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (hs (Units.ext h))
  rw [← diagonalIdeles_val F (a s), diagonalIdeles_rational, splitShear_conj_entry]
  change Global.diagonal F _ * ((Global.diagonal F (s 0) - Global.diagonal F (s 1)) * t) = t
  rw [← map_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

/-- A compact set of conjugates gives a compact set of conjugators modulo the diagonal. -/
theorem exists_compact_split_conjugators (s : Fin 2 → Fˣ) (hs : Function.Injective s)
    {C : Set (↥N)} (hC : IsCompact C) :
    ∃ S : Set (↥N), IsCompact S ∧ ∀ g : N, g⁻¹ * (a s).val * g ∈ C →
      leftQuotientMap Z g ∈ leftQuotientMap Z '' S := by
  have hK := isCompact_standardCompact F 2
  let B := ((K) : Set G) * (Subtype.val '' C) * ((K) : Set G)⁻¹
  have hB : IsCompact B := (hK.mul (hC.image continuous_subtype_val)).mul hK.inv
  let v : G → Adeles F := fun x => diagonal F (((s 0 : F) - (s 1 : F))⁻¹) * x.val 0 1
  have hv : Continuous v := continuous_const.mul (Units.continuous_val.matrix_elem 0 1)
  let T := (splitShear '' (v '' B)) * ((K) : Set G)
  have hT : IsCompact T := ((hB.image hv).image continuous_splitShear).mul hK
  have hN : IsClosed ((N) : Set G) := isClosed_eq (determinantNorm F 2).continuous continuous_const
  refine ⟨Subtype.val ⁻¹' T, hN.isClosedEmbedding_subtypeVal.isCompact_preimage hT, ?_⟩
  intro g hg
  obtain ⟨z,t,k,hk,hgz⟩ := exists_diagonal_shear F g
  have hc : z.val.val⁻¹ * (a s).val.val * z.val.val = (a s).val.val := by
    have he : (a s).val.val * z.val.val = z.val.val * (a s).val.val :=
      congrArg (fun x : Z => x.val.val) (ordinaryDiagonal_commute F (a s) z)
    rw [mul_assoc, he, inv_mul_cancel_left]
  have ht : t ∈ v '' B := by
    refine ⟨k * (g⁻¹ * (a s).val * g).val * k⁻¹,
      mul_mem_mul (mul_mem_mul hk (mem_image_of_mem _ hg)) (inv_mem_inv.mpr hk), ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hgz]
    have he : k * ((z.val.val * (splitShear t * k))⁻¹ * (a s).val.val *
        (z.val.val * (splitShear t * k))) * k⁻¹ =
        (splitShear t)⁻¹ * (z.val.val⁻¹ * (a s).val.val * z.val.val) * splitShear t := by group
    rw [he, hc]
    exact recover_shear F s hs t
  refine ⟨z.val⁻¹ * g, ?_, LeftCosetSpace.mk_subgroup_mul Z z⁻¹ g⟩
  change z.val.val⁻¹ * g.val ∈ T
  rw [hgz, inv_mul_cancel_left]
  exact mul_mem_mul (mem_image_of_mem _ ht) hk

end Langlands.KazhdanPatterson.RankTwoMoments
