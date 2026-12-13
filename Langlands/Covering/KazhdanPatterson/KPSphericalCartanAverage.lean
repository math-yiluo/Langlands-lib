import Langlands.Group.GL.CartanStabilizerIndex
import Langlands.Covering.KazhdanPatterson.KPSphericalCartanSum
import Langlands.Group.GL.IwasawaCartanComparison

/-! # Comparing normalized spherical averages on Cartan representatives -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.TorusConjugateIntegral Conductor Multiplicative
  GeneralLinear.CartanQuotient GeneralLinear.IwasawaCartan Finset

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C E' C' : Type*} [Group E] [Group C] [Group E'] [Group C']

local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ
local notation "q" => LocalField.residueCardinality F

theorem kpDiagonalHalfModulus_sq_pow {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (b : SphericalDominantExponents m) (n : ℕ) :
    kpDiagonalHalfModulus F ((uniformizerDiagonal π b.val) ^ n) ^ 2 =
      ((q : ℝ) ^ (n * (degree b.val).toNat))⁻¹ := by
  have hq : (q : ℝ) ≠ 0 := residueCardinality_pos.ne'
  have he (i j : Fin (m+1)) :
      LocalField.residueNormalizedAbsoluteValue F
        ((((uniformizerDiagonal π b.val ^ n) i : Fˣ) : F) / (uniformizerDiagonal π b.val ^ n) j) =
        ((q : ℝ) ^ (-(b.val i - b.val j))) ^ n := by
    simp only [Pi.pow_apply, uniformizerDiagonal, Units.val_pow_eq_pow_val, ← div_pow,
      map_pow, map_div₀, abv_uniformizer_zpow hπ, ← zpow_sub₀ hq, neg_sub_neg]
    rw [neg_sub]
  unfold kpDiagonalHalfModulus
  simp only [← prod_filter, ← prod_pow]
  simp only [Real.sq_sqrt (AbsoluteValue.nonneg _ _)]
  simp only [he, prod_pow, prod_zpow_eq_zpow_sum hq, sum_neg_distrib]
  change ((q : ℝ) ^ (-degree b.val)) ^ n = _
  rw [zpow_neg, ← Int.toNat_of_nonneg
    (degree_nonneg b.val b.property.1), zpow_natCast, inv_pow, ← pow_mul, Nat.mul_comm, Int.toNat_natCast]

namespace CoverSphericalModel

variable (M : CoverSphericalModel (ValuativeRel.valuation F) m E C) (N : CoverSphericalModel (ValuativeRel.valuation F) m E' C')
  (b : SphericalDominantExponents m)

/-- The factor used to normalize both the basis function and the local average. -/
def cartanFactor : ℂ := kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ b.val) ^ M.n)

theorem cartanFactor_ne_zero : M.cartanFactor b ≠ 0 := kpDiagonalHalfModulus_ne_zero ((uniformizerDiagonal M.ϖ b.val) ^ M.n)

/-- Spherical vector on a left translate of the Cartan representative, divided by its
half modulus. -/
def cartanIntegrand (ω : X) (k p : K) : ℂ :=
  M.sphericalVector ω (M.κ (p * k) * M.t (ofAdd b.val)) / M.cartanFactor b

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cartanStabilizer_le (hM : M.n = 1) (hπ : N.ϖ = M.ϖ) :
    N.cartanStabilizer b ≤ M.cartanStabilizer b := by
  unfold cartanStabilizer
  rw [hM, one_smul, hπ, ← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero N.n_ne_zero),
    succ_nsmul, add_comm (N.n.pred • b.val) b.val]
  exact fun _ h => conjIntegral_add_le M.hϖ b.property.1
    (show Antitone (N.n.pred • b.val) from fun _ _ hle => nsmul_le_nsmul_right (b.property.1 hle) _) h

theorem cartanStabilizer_relIndex (hM : M.n = 1) (hπ : N.ϖ = M.ϖ) :
    (N.cartanStabilizer b).relIndex (M.cartanStabilizer b) = q ^ (N.n.pred * (degree b.val).toNat) := by
  unfold cartanStabilizer
  rw [hM, one_smul, hπ, Subgroup.relIndex_subgroupOf (show conjIntegral v M.ϖ b.val ≤ K from inf_le_left)]
  have he := relIndex_succ_smul M.hϖ b.property.1 N.n.pred
  rw [show N.n.pred + 1 = N.n from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero N.n_ne_zero)] at he
  exact he

theorem cartanFactor_sq (ho : FML.ord F (M.ϖ : F) = 1) :
    M.cartanFactor b ^ 2 = ((q : ℂ) ^ (M.n * (degree b.val).toNat))⁻¹ := by
  unfold cartanFactor
  rw [← Complex.ofReal_pow, kpDiagonalHalfModulus_sq_pow ho]
  push_cast
  rfl

theorem cartanFactor_sq_mul_relIndex (hM : M.n = 1) (hπ : N.ϖ = M.ϖ)
    (ho : FML.ord F (M.ϖ : F) = 1) :
    N.cartanFactor b ^ 2 * ((N.cartanStabilizer b).relIndex (M.cartanStabilizer b) : ℂ) =
      M.cartanFactor b ^ 2 := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (LocalField.residueCardinality_gt_one F).trans' zero_lt_one |>.ne'
  rw [M.cartanStabilizer_relIndex N b hM hπ, M.cartanFactor_sq b ho,
    N.cartanFactor_sq b (hπ.symm ▸ ho), hM, Nat.cast_pow,
    show N.n * (degree b.val).toNat = N.n.pred * (degree b.val).toNat + 1 * (degree b.val).toNat
      from by rw [← add_mul, show N.n.pred + 1 = N.n from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero N.n_ne_zero)],
    pow_add, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), mul_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem finite_cartanQuotient [TopologicalSpace E] [IsTopologicalGroup E]
    (hc : IsCompact (M.κ.range : Set E)) (ho : IsOpen (M.κ.range : Set E)) :
    Finite (K ⧸ M.cartanStabilizer b) := by
  let Q := E ⧸ (M.κ.range ⊔ M.ζ.range)
  let : DiscreteTopology Q := QuotientGroup.discreteTopology (Subgroup.isOpen_mono le_sup_left ho)
  let f : E → Q := fun k => QuotientGroup.mk (k * M.t (ofAdd b.val))
  have hf : Continuous f := QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  have hfin := (hc.image hf).finite_of_discrete
  have hr : Set.range (M.cartanEmbedding b) ⊆ f '' (M.κ.range : Set E) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.κ x.out, ⟨_, rfl⟩, rfl⟩
  let : Finite (Set.range (M.cartanEmbedding b)) := (hfin.subset hr).to_subtype
  exact Finite.of_injective (fun x => (⟨M.cartanEmbedding b x, x, rfl⟩ : Set.range (M.cartanEmbedding b)))
    fun _ _ h => (M.cartanEmbedding b).injective (congrArg Subtype.val h)

lemma sum_cartanIntegrand (ω : X) (hω : ω (ofAdd 1) = M.χ M.tC)
    (J : Subgroup (K)) [Fintype (K ⧸ J)] (hle : J ≤ M.cartanStabilizer b)
    (A : (K → ℂ) →ₗ[ℂ] ℂ) (hA : A 1 = 1) :
    ∑ x : K ⧸ J, A (M.cartanIntegrand b ω x.out) =
      (J.relIndex (M.cartanStabilizer b) : ℂ) * M.cartanSum b ω / M.cartanFactor b := by
  rw [← map_sum]
  have he : ∑ x : K ⧸ J, M.cartanIntegrand b ω x.out =
      ((J.relIndex (M.cartanStabilizer b) : ℂ) * M.cartanSum b ω / M.cartanFactor b) • (1 : K → ℂ) := by
    funext p
    simp only [Finset.sum_apply, cartanIntegrand, ← Finset.sum_div, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, M.sum_sphericalVector_cartan b ω hω J hle p]
  rw [he, map_smul, hA, smul_eq_mul, mul_one]

variable [TopologicalSpace E'] [IsTopologicalGroup E']

/-- Equality of normalized left averages at every integral representative suffices
for equality of the two eigenvalues on this Cartan cell. -/
theorem eigenvalue_eq_of_average (hM : M.n = 1) (hπ : N.ϖ = M.ϖ)
    (ho : FML.ord F (M.ϖ : F) = 1) (hc : IsCompact (N.κ.range : Set E'))
    (hop : IsOpen (N.κ.range : Set E')) (ω η : X)
    (hω : ω (ofAdd 1) = M.χ M.tC) (hη : η (ofAdd 1) = N.χ N.tC)
    (A : (K → ℂ) →ₗ[ℂ] ℂ) (hA : A 1 = 1)
    (he : ∀ k, A (N.cartanIntegrand b η k) = A (M.cartanIntegrand b ω k)) :
    N.sphericalEigenvalue η (N.normalizedCartanFunction b) =
      M.sphericalEigenvalue ω (M.normalizedCartanFunction b) := by
  classical
  let J := N.cartanStabilizer b
  let : Finite (K ⧸ J) := N.finite_cartanQuotient b hc hop
  let : Fintype (K ⧸ J) := Fintype.ofFinite _
  have hs : ∑ x : K ⧸ J, A (N.cartanIntegrand b η x.out) =
      ∑ x : K ⧸ J, A (M.cartanIntegrand b ω x.out) := Finset.sum_congr rfl fun _ _ => he _
  rw [N.sum_cartanIntegrand b η hη J le_rfl A hA,
    M.sum_cartanIntegrand b ω hω J (M.cartanStabilizer_le N b hM hπ) A hA,
    show J.relIndex (N.cartanStabilizer b) = 1 from Subgroup.relIndex_self J,
    Nat.cast_one, one_mul] at hs
  rw [N.sphericalEigenvalue_normalizedCartanFunction b η hη,
    M.sphericalEigenvalue_normalizedCartanFunction b ω hω]
  change N.cartanFactor b * N.cartanSum b η = M.cartanFactor b * M.cartanSum b ω
  calc
    _ = N.cartanFactor b ^ 2 * (N.cartanSum b η / N.cartanFactor b) := by
      field_simp [N.cartanFactor_ne_zero b]
    _ = (N.cartanFactor b ^ 2 * (J.relIndex (M.cartanStabilizer b) : ℂ)) *
        M.cartanSum b ω / M.cartanFactor b := by rw [hs, ← mul_div_assoc, ← mul_assoc]
    _ = _ := by
      rw [show N.cartanFactor b ^ 2 * (J.relIndex (M.cartanStabilizer b) : ℂ) = _ from
        M.cartanFactor_sq_mul_relIndex N b hM hπ ho]
      field_simp [M.cartanFactor_ne_zero b]

end CoverSphericalModel

end Langlands.KazhdanPatterson
