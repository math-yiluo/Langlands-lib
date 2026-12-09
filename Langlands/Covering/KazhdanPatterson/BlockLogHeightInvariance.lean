import Langlands.BaseChange.GeneralLinearBlockConstantTerm
import Langlands.Covering.KazhdanPatterson.KPBlockConstantTermCuspidalStepInputs
import Langlands.Global.AdelicBlockCompactProjection

/-!
# Invariance of the block logarithmic height

The block logarithmic height `blockLogHeight P` on `GL_r(𝔸_K)` is continuous, invariant under
left multiplication by upper unitriangular adelic matrices, and invariant under left
multiplication by rational points of the standard block parabolic `P(K)`.

See the paired Markdown.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear
open scoped NNReal

universe u

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The positions inside one block are numbered increasingly. -/
theorem blockShape_index_strictMono (P : BlockShape r) (j : Fin P.length) :
    StrictMono (P.index j) :=
  Langlands.BaseChange.BlockConstantTerm.blockShape_index_strictMono P j

/-- The product of the Iwasawa norms of the positions of block `j`. -/
def blockIwasawaNorm (P : BlockShape r) (j : Fin P.length) (g : AdelicGL K r) : ℝ≥0ˣ :=
  ∏ i : Fin (P.size j), PrimitiveAdelicHeight.iwasawaNorm K r (P.index j i) g

/-- The component `j` of the block logarithmic height is the logarithm of the block Iwasawa
norm. -/
theorem blockLogHeight_apply_eq_log (P : BlockShape r) (g : AdelicGL K r) (j : Fin P.length) :
    blockLogHeight P g j = Real.log (((blockIwasawaNorm P j g : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [blockIwasawaNorm, Units.coe_prod, NNReal.coe_prod, Real.log_prod]
  · rfl
  · intro i _
    exact NNReal.coe_ne_zero.mpr (PrimitiveAdelicHeight.iwasawaNorm K r _ g).ne_zero

/-- The determinant norm of the diagonal block `j` of an upper triangular adelic matrix is the
product of the idele norms of its diagonal entries. -/
theorem determinantNorm_leviProjection_upperTriangular (P : BlockShape r)
    (β : upperTriangularSubgroup r (Adeles K)) (j : Fin P.length) :
    AdelicBlockDeterminantCharacter.determinantNorm K (P.size j)
        (P.leviProjection (Adeles K) (P.upperTriangularInParabolic (Adeles K) β) j) =
      ∏ i : Fin (P.size j), PrimitiveAdelicHeight.upperTriangularNorm K r (P.index j i) β := by
  have hdet : AdelicGL.determinant K (P.size j)
        (P.leviProjection (Adeles K) (P.upperTriangularInParabolic (Adeles K) β) j) =
      ∏ i : Fin (P.size j),
        PrimitiveAdelicHeight.upperTriangularDiagonal K r β (P.index j i) := by
    apply Units.ext
    rw [Units.coe_prod]
    change Matrix.det
      (P.leviProjection (Adeles K) (P.upperTriangularInParabolic (Adeles K) β) j).val = _
    rw [Matrix.det_of_isUpperTriangular]
    · rfl
    · intro a b hab
      rw [BlockShape.leviProjection_apply]
      exact β.2 (blockShape_index_strictMono P j hab)
  change IdeleAbsoluteValue.full K (AdelicGL.determinant K (P.size j) _) = _
  rw [hdet, map_prod]
  rfl

/-- For `g = β κ` with `β` upper triangular and `κ` in the standard maximal compact subgroup, the
block Iwasawa norm of block `j` is the determinant norm of the diagonal block `j` of `β`. -/
theorem blockIwasawaNorm_borel_mul_compact (P : BlockShape r) (j : Fin P.length)
    (β : upperTriangularSubgroup r (Adeles K)) (κ : PrimitiveAdelicHeight.standardCompact K r) :
    blockIwasawaNorm P j ((β : AdelicGL K r) * (κ : AdelicGL K r)) =
      AdelicBlockDeterminantCharacter.determinantNorm K (P.size j)
        (P.leviProjection (Adeles K) (P.upperTriangularInParabolic (Adeles K) β) j) := by
  rw [determinantNorm_leviProjection_upperTriangular]
  exact Finset.prod_congr rfl fun i _ =>
    PrimitiveAdelicHeight.iwasawaNorm_borel_mul_compact K r _ β κ

/-- The diagonal blocks of an element of `P(𝔸_K)` in the standard maximal compact subgroup have
determinant norm `1`. -/
theorem determinantNorm_leviProjection_of_mem_standardCompact (P : BlockShape r)
    (x : P.parabolic (Adeles K)) (hx : x.val ∈ PrimitiveAdelicHeight.standardCompact K r)
    (j : Fin P.length) :
    AdelicBlockDeterminantCharacter.determinantNorm K (P.size j)
      (P.leviProjection (Adeles K) x j) = 1 :=
  RankinSelberg.LastRowReduction.eq_one_of_isCompact
    (AdelicBlockDeterminantCharacter.determinantNorm K (P.size j)).toMonoidHom
    (AdelicBlockDeterminantCharacter.determinantNorm K (P.size j)).continuous
    (PrimitiveAdelicHeight.standardCompact K (P.size j))
    (PrimitiveAdelicHeight.isCompact_standardCompact K (P.size j))
    (AdelicBlockParabolic.leviProjection_mem_standardCompact P K x hx j)

/-- The diagonal blocks of a rational point of `P` have determinant norm `1` (product formula). -/
theorem determinantNorm_leviProjection_rational (P : BlockShape r) (γ : P.parabolic K)
    (j : Fin P.length) :
    AdelicBlockDeterminantCharacter.determinantNorm K (P.size j)
      (P.leviProjection (Adeles K) (AdelicBlockParabolic.rational K P γ) j) = 1 := by
  rw [AdelicBlockDeterminantCharacter.leviProjection_rational]
  exact AdelicBlockDeterminantCharacter.determinantNorm_rational K _ _

/-- The block Iwasawa norms are invariant under left multiplication by `P(K)`. -/
theorem blockIwasawaNorm_rational_mul (P : BlockShape r) (j : Fin P.length)
    (γ : RationalGL K r) (hγ : γ ∈ P.parabolic K) (g : AdelicGL K r) :
    blockIwasawaNorm P j (AdelicGL.rational K r γ * g) = blockIwasawaNorm P j g := by
  obtain ⟨β, κ, hg, hβ, hκ⟩ := PrimitiveAdelicHeight.exists_isStandardIwasawaFactorization K r g
  obtain ⟨β', κ', hγβ, hβ', hκ'⟩ :=
    PrimitiveAdelicHeight.exists_isStandardIwasawaFactorization K r
      (AdelicGL.rational K r γ * β)
  have h1 : AdelicGL.rational K r γ * g = β' * (κ' * κ) := by
    rw [hg, ← mul_assoc, hγβ, mul_assoc]
  have hle := P.upperTriangularSubgroup_le_parabolic (Adeles K)
  have hκP : κ' ∈ P.parabolic (Adeles K) := by
    have : κ' = β'⁻¹ * (AdelicGL.rational K r γ * β) := by rw [hγβ]; group
    rw [this]
    exact mul_mem (inv_mem (hle hβ'))
      (mul_mem (AdelicBlockParabolic.rational K P ⟨γ, hγ⟩).2 (hle hβ))
  have hx : P.upperTriangularInParabolic (Adeles K) ⟨β', hβ'⟩ =
      AdelicBlockParabolic.rational K P ⟨γ, hγ⟩ *
        P.upperTriangularInParabolic (Adeles K) ⟨β, hβ⟩ * (⟨κ', hκP⟩ : P.parabolic (Adeles K))⁻¹ := by
    apply Subtype.ext
    change β' = AdelicGL.rational K r γ * β * κ'⁻¹
    rw [hγβ]
    group
  have hd := congrArg (fun x => AdelicBlockDeterminantCharacter.determinantNorm K (P.size j)
    (P.leviProjection (Adeles K) x j)) hx
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] at hd
  rw [determinantNorm_leviProjection_rational,
    determinantNorm_leviProjection_of_mem_standardCompact P ⟨κ', hκP⟩ hκ', one_mul,
    inv_one, mul_one] at hd
  have e1 := blockIwasawaNorm_borel_mul_compact P j ⟨β', hβ'⟩ ⟨κ' * κ, mul_mem hκ' hκ⟩
  have e2 := blockIwasawaNorm_borel_mul_compact P j ⟨β, hβ⟩ ⟨κ, hκ⟩
  rw [h1, hg, e1, e2, hd]

/-- The block logarithmic height is invariant under left multiplication by `P(K)`. -/
theorem blockLogHeight_rational_mul (P : BlockShape r) (γ : RationalGL K r)
    (hγ : γ ∈ P.parabolic K) (g : AdelicGL K r) :
    blockLogHeight P (AdelicGL.rational K r γ * g) = blockLogHeight P g := by
  funext j
  rw [blockLogHeight_apply_eq_log, blockLogHeight_apply_eq_log,
    blockIwasawaNorm_rational_mul P j γ hγ]

/-- The block logarithmic height is invariant under left multiplication by an upper triangular
adelic matrix with diagonal entries `1`. -/
theorem blockLogHeight_mul_of_unitriangular (P : BlockShape r) (u : AdelicGL K r)
    (hu : u.val.IsUpperTriangular) (hd : ∀ i, u.val i i = 1) (g : AdelicGL K r) :
    blockLogHeight P (u * g) = blockLogHeight P g := by
  have h1 : ∀ i, PrimitiveAdelicHeight.upperTriangularNorm K r i ⟨u, hu⟩ = 1 := by
    intro i
    change IdeleAbsoluteValue.full K
      (PrimitiveAdelicHeight.upperTriangularDiagonal K r ⟨u, hu⟩ i) = 1
    rw [show PrimitiveAdelicHeight.upperTriangularDiagonal K r ⟨u, hu⟩ i = 1 from
      Units.ext (hd i), map_one]
  funext j
  refine Finset.sum_congr rfl fun i _ => ?_
  have := PrimitiveAdelicHeight.iwasawaNorm_mul_left K r (P.index j i) ⟨u, hu⟩ g
  change PrimitiveAdelicHeight.iwasawaNorm K r (P.index j i) (u * g) = _ at this
  rw [this, h1, one_mul]

/-- The block logarithmic height is continuous. -/
theorem continuous_blockLogHeight (P : BlockShape r) :
    Continuous (blockLogHeight (K := K) P) := by
  refine continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_
  exact (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (PrimitiveAdelicHeight.continuous_iwasawaNorm K r _))).log
      fun g => NNReal.coe_ne_zero.mpr (PrimitiveAdelicHeight.iwasawaNorm K r _ g).ne_zero

end Langlands.KazhdanPatterson
