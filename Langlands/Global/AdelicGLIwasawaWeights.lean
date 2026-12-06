import Langlands.Global.AdelicGLCompactIwasawa
import Langlands.Global.RankinSelberg.CompactFactorDescent
import Langlands.Topology.CompactNormCharacter
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Diagonal norm weights in the adelic Iwasawa decomposition of `GL(n)` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open NumberField GeneralLinear Topology
open scoped NNReal Pointwise

universe u

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

private abbrev Borel := upperTriangularSubgroup n (Adeles F)

/-- The idele norm of one diagonal entry, as a continuous character of the adelic Borel. -/
def upperTriangularNorm (i : Fin n) : Borel F n →ₜ* ℝ≥0ˣ where
  toFun b := IdeleAbsoluteValue.full F (upperTriangularDiagonal F n b i)
  map_one' := by
    change IdeleAbsoluteValue.full F (upperTriangularDiagonal F n 1 i) = 1
    rw [show upperTriangularDiagonal F n 1 i = 1 by
      apply Units.ext
      exact Matrix.one_apply_eq i, map_one]
  map_mul' b b' := by
    change IdeleAbsoluteValue.full F (upperTriangularDiagonal F n (b * b') i) =
      IdeleAbsoluteValue.full F (upperTriangularDiagonal F n b i) *
        IdeleAbsoluteValue.full F (upperTriangularDiagonal F n b' i)
    rw [← map_mul]
    congr 1
    apply Units.ext
    exact diag_mul_of_isUpperTriangular b.2 b'.2 i
  continuous_toFun := (IdeleAbsoluteValue.full F).continuous.comp
    ((continuous_apply i).comp (continuous_upperTriangularDiagonal F n))

private theorem upperTriangularNorm_eq_one_of_mem_compact (i : Fin n) (b : Borel F n)
    (hb : (b : AdelicGL F n) ∈ standardCompact F n) : upperTriangularNorm F n i b = 1 :=
  Langlands.RankinSelberg.LastRowReduction.eq_one_of_isCompact
    (upperTriangularNorm F n i).toMonoidHom (upperTriangularNorm F n i).continuous
    ((standardCompact F n).comap (Borel F n).subtype)
    ((isClosed_adelicUpperTriangular F n).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_standardCompact F n)) hb

private theorem exists_borel_mul_compact (g : AdelicGL F n) :
    ∃ b : Borel F n, ∃ k : standardCompact F n, g = (b : AdelicGL F n) * k := by
  obtain ⟨b, k, hg, hb, hk⟩ := exists_isStandardIwasawaFactorization F n g
  exact ⟨⟨b, hb⟩, ⟨k, hk⟩, hg⟩

/-- The idele norm of diagonal entry `i` of the upper triangular factor of an Iwasawa
decomposition. The norm is independent of the factorization. -/
def iwasawaNorm (i : Fin n) (g : AdelicGL F n) : ℝ≥0ˣ :=
  upperTriangularNorm F n i (exists_borel_mul_compact F n g).choose

theorem iwasawaNorm_borel_mul_compact (i : Fin n) (b : Borel F n) (k : standardCompact F n) :
    iwasawaNorm F n i ((b : AdelicGL F n) * k) = upperTriangularNorm F n i b := by
  let g : AdelicGL F n := (b : AdelicGL F n) * k
  let b₀ := (exists_borel_mul_compact F n g).choose
  obtain ⟨k₀, hg⟩ := (exists_borel_mul_compact F n g).choose_spec
  change g = (b₀ : AdelicGL F n) * k₀ at hg
  have h : ((b₀⁻¹ * b : Borel F n) : AdelicGL F n) = (k₀ * k⁻¹ : standardCompact F n) := by
    change (b₀ : AdelicGL F n)⁻¹ * b = (k₀ : AdelicGL F n) * (k : AdelicGL F n)⁻¹
    calc
      _ = (b₀ : AdelicGL F n)⁻¹ * g * (k : AdelicGL F n)⁻¹ := by dsimp [g]; group
      _ = _ := by rw [hg]; group
  have h₁ := upperTriangularNorm_eq_one_of_mem_compact F n i (b₀⁻¹ * b)
    (h ▸ (k₀ * k⁻¹).property)
  rw [map_mul, map_inv, inv_mul_eq_one] at h₁
  exact h₁

theorem continuous_iwasawaNorm (i : Fin n) : Continuous (iwasawaNorm F n i) := by
  have hsurj : Function.Surjective (fun z : Borel F n × standardCompact F n =>
      (z.1 : AdelicGL F n) * z.2) := by
    intro g
    obtain ⟨b, k, hg⟩ := exists_borel_mul_compact F n g
    exact ⟨(b, k), hg.symm⟩
  have hq := Langlands.Global.RankinSelbergGlobal.GaugeDescent.isQuotientMap_subgroup_mul_compact (Borel F n)
    (standardCompact F n) (isClosed_adelicUpperTriangular F n) (isCompact_standardCompact F n) hsurj
  apply hq.continuous_iff.mpr
  have heq : iwasawaNorm F n i ∘ (fun z : Borel F n × standardCompact F n =>
      (z.1 : AdelicGL F n) * z.2) =
      (upperTriangularNorm F n i) ∘ Prod.fst := by
    funext z
    exact iwasawaNorm_borel_mul_compact F n i z.1 z.2
  rw [heq]
  exact (upperTriangularNorm F n i).continuous.comp continuous_fst

theorem iwasawaNorm_mul_left (i : Fin n) (b : Borel F n) (g : AdelicGL F n) :
    iwasawaNorm F n i ((b : AdelicGL F n) * g) =
      upperTriangularNorm F n i b * iwasawaNorm F n i g := by
  obtain ⟨b₀, k, rfl⟩ := exists_borel_mul_compact F n g
  rw [← mul_assoc, ← Subgroup.coe_mul, iwasawaNorm_borel_mul_compact, map_mul,
    iwasawaNorm_borel_mul_compact]

theorem iwasawaNorm_mul_right (i : Fin n) (g : AdelicGL F n) (k : standardCompact F n) :
    iwasawaNorm F n i (g * k) = iwasawaNorm F n i g := by
  obtain ⟨b, k₀, rfl⟩ := exists_borel_mul_compact F n g
  rw [mul_assoc, ← Subgroup.coe_mul, iwasawaNorm_borel_mul_compact, iwasawaNorm_borel_mul_compact]

/-- The positive spherical weight with diagonal norm exponents `s`. -/
def iwasawaWeight (s : Fin n → ℝ) (g : AdelicGL F n) : ℝ :=
  ∏ i, (((iwasawaNorm F n i g : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ s i

theorem iwasawaWeight_pos (s : Fin n → ℝ) (g : AdelicGL F n) : 0 < iwasawaWeight F n s g := by
  apply Finset.prod_pos
  intro i _
  exact Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm F n i g).ne_zero)) _

theorem continuous_iwasawaWeight (s : Fin n → ℝ) : Continuous (iwasawaWeight F n s) := by
  apply continuous_finsetProd
  intro i _
  exact (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuous_iwasawaNorm F n i))).rpow_const
      (fun g => Or.inl (NNReal.coe_ne_zero.mpr (iwasawaNorm F n i g).ne_zero))

theorem iwasawaWeight_mul_left (s : Fin n → ℝ) (b : Borel F n) (g : AdelicGL F n) :
    iwasawaWeight F n s ((b : AdelicGL F n) * g) =
      (∏ i, (((upperTriangularNorm F n i b : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ s i) *
        iwasawaWeight F n s g := by
  unfold iwasawaWeight
  simp_rw [iwasawaNorm_mul_left, Units.val_mul, NNReal.coe_mul,
    Real.mul_rpow (by positivity : 0 ≤ ((↑(upperTriangularNorm F n _ b) : ℝ≥0) : ℝ))
      (by positivity : 0 ≤ ((↑(iwasawaNorm F n _ g) : ℝ≥0) : ℝ))]
  rw [Finset.prod_mul_distrib]

theorem iwasawaWeight_borel_mul_compact (s : Fin n → ℝ) (b : Borel F n) (k : standardCompact F n) :
    iwasawaWeight F n s ((b : AdelicGL F n) * k) =
      ∏ i, (((upperTriangularNorm F n i b : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ s i := by
  simp only [iwasawaWeight, iwasawaNorm_borel_mul_compact]

/-- Right translation by a compact set changes a spherical weight by at most a fixed factor. -/
theorem exists_iwasawaWeight_mul_le_of_isCompact (s : Fin n → ℝ) {C : Set (AdelicGL F n)}
    (hC : IsCompact C) : ∃ M : ℝ, 0 < M ∧ ∀ g h, h ∈ C →
      iwasawaWeight F n s (g * h) ≤ M * iwasawaWeight F n s g := by
  obtain ⟨M, hM⟩ := (((isCompact_standardCompact F n).mul hC).image
    (continuous_iwasawaWeight F n s)).bddAbove
  refine ⟨max 1 M, by positivity, ?_⟩
  intro g h hh
  obtain ⟨b, k, rfl⟩ := exists_borel_mul_compact F n g
  have hkh := hM ⟨(k : AdelicGL F n) * h, Set.mul_mem_mul k.2 hh, rfl⟩
  rw [mul_assoc, iwasawaWeight_mul_left, iwasawaWeight_borel_mul_compact, mul_comm (max 1 M)]
  exact mul_le_mul_of_nonneg_left (le_trans hkh (le_max_right _ _)) (Finset.prod_nonneg fun _ _ =>
    Real.rpow_nonneg (by positivity) _)

end Langlands.Global.PrimitiveAdelicHeight
