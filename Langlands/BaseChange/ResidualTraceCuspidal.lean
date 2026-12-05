import Langlands.BaseChange.ResidualTraceTest
import Langlands.Algebra.IrreducibleCharpoly
import Langlands.BaseChange.CuspForm
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.Representation.LevelZero.JacquetVanishing
import Langlands.Group.GL.TwoBlockUnipotent
import Langlands.Group.GL.TriangularParabolic

/-!
# Vanishing constant terms of the residual trace test function

Let `F` be a nonarchimedean local field, `ϖ` a uniformizer, `χ` a nontrivial additive
character of the residue field, and `γ₀` an integral `(m + 1) × (m + 1)` matrix whose reduction
is invertible and has an irreducible characteristic polynomial over the residue field. Then the
residual trace test function `testFunction γ₀ ϖ χ` has vanishing constant terms along every
proper standard block parabolic. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.ResidualTrace

open ValuativeRel Matrix AffineGeneric IntegralMatrixReduction MeasureTheory GeneralLinear
  HarmonicAnalysis

universe u

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

local notation "v" => ValuativeRel.valuation F

/-- For every block shape with at least two blocks and every `x`, some element `u` of the block
unipotent radical has a conjugate `a = x u x⁻¹` that is integral with integral inverse, is
congruent to `1` modulo the maximal ideal, and gives a prescribed residual phase. -/
theorem exists_unipotent_phase_eq {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hγ₀ : IsIntegralMatrix γ₀)
    (hirr : Irreducible (reduce γ₀).charpoly) (t0 : Residue F)
    (x : GeneralLinear (m + 1) F) (B : BlockShape (m + 1)) (hB : 2 ≤ B.length) :
    ∃ u0 ∈ B.unipotentSubgroup F,
      IsIntegralMatrix (((x * u0 * x⁻¹)⁻¹ : GeneralLinear (m + 1) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
      IsSmallMatrix (((x * u0 * x⁻¹ : GeneralLinear (m + 1) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) - 1) ∧
      resOf ((ϖ : F)⁻¹ * ((((x * u0 * x⁻¹ : GeneralLinear (m + 1) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) - 1) * γ₀).trace) = t0 := by
  obtain ⟨b, hb, k, hk, hxbk⟩ := GeneralLinear.Iwasawa.exists_upperTriangular_mul (valuation F) x⁻¹
  rw [Conductor.mem_integralSubgroup] at hk
  have hki : IsIntegralMatrix (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := hk.1
  have hki' : IsIntegralMatrix ((k⁻¹ : GeneralLinear (m + 1) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) := hk.2
  set δ : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * γ₀ *
      ((k⁻¹ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) with hδ
  have hδi : IsIntegralMatrix δ := (hki.mul hγ₀).mul hki'
  have hKK : reduce ((k⁻¹ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      reduce (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1 := by
    rw [← reduce_mul hki' hki, ← Units.val_mul, inv_mul_cancel, Units.val_one, reduce_one]
  have hδirr : Irreducible (reduce δ).charpoly := by
    rw [hδ, reduce_mul (hki.mul hγ₀) hki', reduce_mul hki hγ₀, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, hKK, Matrix.one_mul]
    exact hirr
  obtain ⟨i, j, a, b', hji, hne⟩ : ∃ (i j : Fin B.length) (a : Fin (B.size i))
      (b' : Fin (B.size j)), j < i ∧ reduce δ (B.index i a) (B.index j b') ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact IrreducibleCharpoly.not_irreducible_charpoly_of_blockUpper B hB _ hcon hδirr
  set p := B.index j b' with hp
  set q := B.index i a with hq
  have hpq : p < q := B.index_lt_index_of_block_lt hji b' a
  have hδqp : v (δ q p) ≤ 1 := hδi q p
  obtain ⟨t, ht, hres⟩ := exists_resOf_eq (t0 / resOf (δ q p))
  set c : F := (ϖ : F) * t with hc
  have hcv : v c < 1 := by
    rw [hc, Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le hϖ.1 ht
  set w : GeneralLinear (m + 1) F := Matrix.GeneralLinearGroup.transvection p q hpq.ne c with hw
  have hwval : (w : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1 + Matrix.single p q c := rfl
  have hwinv : ((w⁻¹ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      1 + Matrix.single p q (-c) := rfl
  have hsingle : ∀ d : F, v d < 1 → IsSmallMatrix (Matrix.single p q d) := by
    intro d hd i' j'
    rw [Matrix.single_apply]
    split_ifs
    · exact hd
    · rw [Valuation.map_zero]
      exact zero_lt_one
  have hwU : w ∈ B.unipotentSubgroup F := by
    rw [B.mem_unipotentSubgroup_iff_isStrictUpper, hwval, add_sub_cancel_left]
    intro i' j' a' b'' hle
    rw [Matrix.single_apply_of_ne]
    rintro ⟨h1, h2⟩
    have e1 : j = i' := congrArg Sigma.fst
      (B.indexEquiv.injective h1 : (⟨j, b'⟩ : B.Index) = ⟨i', a'⟩)
    have e2 : i = j' := congrArg Sigma.fst
      (B.indexEquiv.injective h2 : (⟨i, a⟩ : B.Index) = ⟨j', b''⟩)
    subst e1 e2
    exact absurd hle (not_le.mpr hji)
  have hbP : b ∈ B.parabolic F := B.mem_parabolic_of_isUpperTriangular b hb
  refine ⟨b * w * b⁻¹, B.conj_mem_unipotentSubgroup hbP hwU, ?_⟩
  have hconj : x * (b * w * b⁻¹) * x⁻¹ = k⁻¹ * w * k := by
    have hx : x = (b * k)⁻¹ := by rw [← hxbk, inv_inv]
    rw [hx, inv_inv]
    group
  have hinv : (k⁻¹ * w * k)⁻¹ = k⁻¹ * w⁻¹ * k := by group
  have hsub : ((k⁻¹ * w * k : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) -
      1 = ((k⁻¹ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        Matrix.single p q c * (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
    rw [Units.val_mul, Units.val_mul, hwval, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, add_sub_cancel_left]
  rw [hconj]
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, Units.val_mul, Units.val_mul, hwinv]
    exact (hki'.mul (isIntegralMatrix_one.add (hsingle _ (by rwa [Valuation.map_neg])).isIntegralMatrix)).mul hki
  · rw [hsub]
    exact (hki'.mul_small (hsingle c hcv)).mul_integral hki
  · rw [hsub]
    have htr : (((k⁻¹ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        Matrix.single p q c * (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * γ₀).trace =
          c * δ q p := by
      rw [show ((k⁻¹ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          Matrix.single p q c * (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * γ₀ =
          ((k⁻¹ : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
            (Matrix.single p q c * ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * γ₀)) by
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_single_mul, smul_eq_mul]
    rw [htr, hc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero ϖ), one_mul,
      resOf_mul ht hδqp, hres]
    have hne' : resOf (δ q p) ≠ 0 := hne
    exact div_mul_cancel₀ t0 hne'

section Topology

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Cuspidality.** For a uniformizer `ϖ`, a nontrivial additive character `χ` of the residue
field and an integral `γ₀` whose reduction is invertible with irreducible characteristic
polynomial, the residual trace test function has vanishing constant terms. -/
theorem hasVanishingConstantTerms_testFunction {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {χ : AddChar (Residue F) ℂ} (hχ : χ ≠ 1)
    {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hγ₀ : IsIntegralMatrix γ₀)
    (hdet : (reduce γ₀).det ≠ 0) (hirr : Irreducible (reduce γ₀).charpoly) :
    HasVanishingConstantTerms (testFunction γ₀ ϖ χ) := by
  let _ : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
  have _ : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
  intro B hB μ hμ
  let U := B.unipotentSubgroup F
  have hcont : Continuous (testFunction γ₀ ϖ χ) :=
    (isLocallyConstant_testFunction ϖ χ).continuous
  have hcs : HasCompactSupport (testFunction γ₀ ϖ χ) :=
    hasCompactSupport_testFunction ϖ χ hγ₀ hdet
  have hint : ∀ x y : GeneralLinear (m + 1) F,
      Integrable (fun u : U => testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y)) μ := by
    intro x y
    let t := (Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)
    have ht : Topology.IsClosedEmbedding (fun u : U => t u.val) :=
      t.isClosedEmbedding.comp (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal
    exact (hcont.comp ht.continuous).integrable_of_hasCompactSupport
      (hcs.comp_isClosedEmbedding ht)
  refine ⟨hint, fun x y => ?_⟩
  obtain ⟨t0, ht0⟩ : ∃ t, χ t ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (DFunLike.ext _ _ fun s => by rw [h s, AddChar.one_apply])
  obtain ⟨u0, hu0, hai, ha1, hphase⟩ := exists_unipotent_phase_eq hϖ hγ₀ hirr t0 x B hB
  change ∫ u : U, testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y) ∂μ = 0
  have key : ∫ u : U, testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y) ∂μ =
      χ t0 * ∫ u : U, testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y) ∂μ := by
    calc ∫ u : U, testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y) ∂μ
        = ∫ u : U, testFunction γ₀ ϖ χ
            (x * ((⟨u0, hu0⟩ * u : U) : GeneralLinear (m + 1) F) * y) ∂μ :=
          (integral_mul_left_eq_self
            (fun u : U => testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y))
            ⟨u0, hu0⟩).symm
      _ = ∫ u : U, χ t0 * testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y) ∂μ := by
          congr 1
          funext u
          have he : x * ((⟨u0, hu0⟩ * u : U) : GeneralLinear (m + 1) F) * y =
              (x * u0 * x⁻¹) * (x * (u : GeneralLinear (m + 1) F) * y) := by
            simp only [Subgroup.coe_mul]
            group
          rw [he, testFunction_mul_left ϖ χ hϖ hγ₀ hai ha1, hphase]
      _ = _ := integral_const_mul _ _
  have h0 : (1 - χ t0) *
      ∫ u : U, testFunction γ₀ ϖ χ (x * (u : GeneralLinear (m + 1) F) * y) ∂μ = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h).symm ht0
  · exact h

end Topology

end Langlands.BaseChange.ResidualTrace
