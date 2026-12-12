import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerUnitIdentity
import Langlands.LocalField.FiniteExtension
import Mathlib.Algebra.Ring.GeomSum

/-! # Weyl factors for coprime powers tending to the identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter BaseChange LocalField
open GeneralLinearGroup (integralSubgroup)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

/-- A valuation unit whose residue has finite multiplicative order coprime to `n`.
The condition is expressed by a positive exponent coprime to `n` that kills the residue. -/
def HasCoprimeResidueOrder {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (n : ℕ) (x : F) : Prop :=
  v x = 1 ∧ ∃ m : ℕ, 0 < m ∧ n.Coprime m ∧ v (1 - x ^ m) < 1

/-- Raising a valuation unit to the `n`-th power preserves its valuation distance from one
if `n` is a valuation unit and the residue of the given unit has order coprime to `n`. -/
theorem valuation_one_sub_pow_eq_of_coprime {F Γ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {x : F} {n m : ℕ}
    (hx : v x = 1) (hn : v (n : F) = 1) (hnm : n.Coprime m)
    (hm : v (1 - x ^ m) < 1) : v (1 - x ^ n) = v (1 - x) := by
  let a : v.valuationSubring := ⟨x, hx.le⟩
  let ρ := IsLocalRing.residue v.valuationSubring
  have hres (k : ℕ) : ρ a ^ k = 1 ↔ v (1 - x ^ k) < 1 := by
    rw [eq_comm, ← sub_eq_zero, ← map_one ρ, ← map_pow, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
    rfl
  have hunit (b : v.valuationSubring) (hb : ρ b ≠ 0) : v b = 1 := by
    have h := hb
    rw [Ne, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff] at h
    exact le_antisymm b.property (le_of_not_gt h)
  by_cases ha : ρ a = 1
  · let b : v.valuationSubring := ∑ i ∈ Finset.range n, a ^ i
    have hb : ρ b = ρ (n : v.valuationSubring) := by
      simp [b, ha]
    have hn' : ρ (n : v.valuationSubring) ≠ 0 := by
      rw [Ne, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
      change ¬ v (n : F) < 1
      simp [hn]
    have heq : (b : F) * (1 - x) = 1 - x ^ n := by
      simpa [b, a] using congrArg (fun z : v.valuationSubring => (z : F))
        (geom_sum_mul_neg a n)
    rw [← heq, map_mul, hunit _ (hb.symm ▸ hn'), one_mul]
  · have han : ρ a ^ n ≠ 1 := by
      intro han
      apply ha
      apply orderOf_eq_one_iff.mp
      apply Nat.dvd_one.mp
      rw [← hnm.gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr han)
        (orderOf_dvd_iff_pow_eq_one.mpr ((hres m).mpr hm))
    have hv (k : ℕ) : v (1 - x ^ k) ≤ 1 := by
      apply v.map_sub_le
      · simp
      · simp [hx]
    have h1 : v (1 - x ^ 1) = 1 :=
      le_antisymm (hv 1) (le_of_not_gt fun h => ha (by simpa using (hres 1).mpr h))
    rw [le_antisymm (hv n) (le_of_not_gt fun h => han ((hres n).mpr h))]
    simpa only [pow_one] using h1.symm

/-- Coprime powers tending to one give a residue order coprime to `n`. -/
theorem hasCoprimeResidueOrder_of_tendsto {E : Type*} [NormedField E]
    [IsUltrametricDist E] {x : E} {n q : ℕ} (hq : 0 < q) (hnq : n.Coprime q)
    (hx : Tendsto (fun j : ℕ => x ^ (q ^ j)) atTop (𝓝 1)) :
    HasCoprimeResidueOrder (NormedField.valuation (K := E)) n x := by
  let v := NormedField.valuation (K := E)
  have hTop : Tendsto (fun j : ℕ => ‖1 - x ^ (q ^ j)‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := (1 : E))).sub hx).norm
  obtain ⟨j, hj⟩ := (hTop.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
  have hm : v (1 - x ^ (q ^ j)) < 1 := hj
  have hp : v x ^ (q ^ j) = 1 := by
    rw [← map_pow]
    have h := v.map_sub_eq_of_lt_left (x := 1) (y := 1 - x ^ (q ^ j))
      (by simpa only [map_one] using hm)
    simpa only [sub_sub_cancel, map_one] using h
  have hu : v x = 1 :=
    (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ v x) (pow_ne_zero _ hq.ne')).mp hp
  exact ⟨hu, q ^ j, pow_pos hq j, hnq.pow_right j, hm⟩

private theorem norm_one_sub_pow_eq_of_tendsto {E : Type*} [NormedField E]
    [IsUltrametricDist E] {x : E} {n q : ℕ} (hq : 0 < q) (hnq : n.Coprime q)
    (hn : ‖(n : E)‖ = 1) (hx : Tendsto (fun j : ℕ => x ^ (q ^ j)) atTop (𝓝 1)) :
    ‖1 - x ^ n‖ = ‖1 - x‖ := by
  obtain ⟨hu, _, _, hnm, hm⟩ := hasCoprimeResidueOrder_of_tendsto hq hnq hx
  exact congrArg NNReal.toReal
    (valuation_one_sub_pow_eq_of_coprime _ hu (NNReal.eq hn) hnm hm)

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local instance baseNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F

private theorem residueNormalizedAbsoluteValue_eq_iff_norm_eq (x y : F) :
    residueNormalizedAbsoluteValue F x = residueNormalizedAbsoluteValue F y ↔
      ‖x‖ = ‖y‖ := by
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  change ((WithZeroMulInt.toNNReal hq.ne_zero (FML.normalizedMultiplicativeValuation F x) : ℝ≥0) :
      ℝ) = (WithZeroMulInt.toNNReal hq.ne_zero (FML.normalizedMultiplicativeValuation F y) : ℝ≥0) ↔ _
  rw [NNReal.coe_inj, (WithZeroMulInt.toNNReal_strictMono hq).injective.eq_iff]
  rw [show (‖x‖ = ‖y‖) ↔ ValuativeRel.valuation F x = ValuativeRel.valuation F y by
    rw [le_antisymm_iff, LocalGalois.localNormedField_le, LocalGalois.localNormedField_le,
      ← le_antisymm_iff]]
  exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).injective.eq_iff

private theorem kpWeylDiscriminantFactor_pow_eq_of_split
    {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]
    (g : GeneralLinear r F) (hn : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hg : HasCoprimePowersTendingToOne n g)
    (h : GeneralLinear r E) (d : Fin r → Eˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) g * h = diagonalUnits d) :
    kpWeylDiscriminantFactor (g ^ n) = kpWeylDiscriminantFactor g := by
  classical
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.normedAlgebra F E
  let := LocalField.FiniteExtension.ultrametric F E
  let φ : GeneralLinear r F →* GeneralLinear r E := Matrix.GeneralLinearGroup.map (algebraMap F E)
  change h⁻¹ * φ g * h = diagonalUnits d at hd
  obtain ⟨q, hq, hnq, hTop⟩ := hg
  have hφ : Continuous φ := (continuous_algebraMap F E).generalLinearGroup_map
  have hpow (k : ℕ) : h⁻¹ * φ (g ^ k) * h = diagonalUnits (d ^ k) := by
    rw [map_pow φ, map_pow diagonalUnits, ← hd]
    simpa only [inv_inv] using (conj_pow (a := h⁻¹) (b := φ g) (i := k)).symm
  have hEval (i : Fin r) : Tendsto (fun j : ℕ => (d i : E) ^ (q ^ j)) atTop (𝓝 1) := by
    have hC : Continuous (fun x : GeneralLinear r F => (h⁻¹ * φ x * h).val i i) :=
      (Units.continuous_val.matrix_elem i i).comp ((continuous_const.mul hφ).mul continuous_const)
    have hT : Tendsto (fun j : ℕ => (h⁻¹ * φ (g ^ (q ^ j)) * h).val i i)
        atTop (𝓝 ((h⁻¹ * φ 1 * h).val i i)) := (hC.tendsto 1).comp hTop
    simpa only [hpow, diagonalUnits_val, Matrix.diagonal_apply_eq,
      Pi.pow_apply, Units.val_pow_eq_pow_val, map_one, mul_one, inv_mul_cancel,
      Units.val_one, Matrix.one_apply_eq] using hT
  have hnE : ‖(n : E)‖ = 1 := by
    have hnF := (residueNormalizedAbsoluteValue_eq_iff_norm_eq (n : F) 1).mp
      (hn.trans (map_one (residueNormalizedAbsoluteValue F)).symm)
    rw [← map_natCast (algebraMap F E), norm_algebraMap', hnF, norm_one]
  have hD : ‖algebraMap F E (weylDiscriminant (g ^ n))‖ =
      ‖algebraMap F E (weylDiscriminant g)‖ := by
    rw [map_weylDiscriminant_eq_prod_of_conj (algebraMap F E) _ h (d ^ n) (hpow n),
      map_weylDiscriminant_eq_prod_of_conj (algebraMap F E) _ h d hd, norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← div_pow]
    have hRatio : Tendsto (fun j : ℕ => ((d p.1 : E) / d p.2) ^ (q ^ j)) atTop (𝓝 1) := by
      have hT : Tendsto (fun j : ℕ => (d p.1 : E) ^ (q ^ j) / (d p.2 : E) ^ (q ^ j))
          atTop (𝓝 ((1 : E) / 1)) := (hEval p.1).div (hEval p.2) one_ne_zero
      simpa only [← div_pow, div_one] using hT
    exact norm_one_sub_pow_eq_of_tendsto hq hnq hnE hRatio
  rw [norm_algebraMap', norm_algebraMap'] at hD
  unfold kpWeylDiscriminantFactor
  rw [(residueNormalizedAbsoluteValue_eq_iff_norm_eq _ _).mpr hD]

/-- On the regular semisimple locus of the power map, coprime powers tending to the
identity imply that the `n`-th power has the same Weyl factor as the element itself. -/
theorem kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime
    (g : GeneralLinear r F) (hn : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hg : HasCoprimePowersTendingToOne n g) (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    kpWeylDiscriminantFactor (g ^ n) = kpWeylDiscriminantFactor g := by
  classical
  let E := (g ^ n).val.charpoly.SplittingField
  let φ : GeneralLinear r F →* GeneralLinear r E := Matrix.GeneralLinearGroup.map (algebraMap F E)
  let A := (φ (g ^ n)).val
  have hsep : A.charpoly.Separable := by
    change ((g ^ n).val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  have hsplit : A.charpoly.Splits := by
    change ((g ^ n).val.map (algebraMap F E)).charpoly.Splits
    rw [Matrix.charpoly_map]
    exact Polynomial.SplittingField.splits _
  obtain ⟨w, d, hd, hw⟩ := WeylTorus.exists_mul_eq_diagonal_mul _ hsep hsplit
  let b := w * φ g * w⁻¹
  have hbpow : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (g ^ n) * w⁻¹ by
      rw [map_pow φ]; exact conj_pow (a := w) (b := φ g) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hcomm : b.val * Matrix.diagonal d = Matrix.diagonal d * b.val := by
    rw [← hbpow]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have hdiag : b.val = Matrix.diagonal b.val.diag :=
    WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
  obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp (hdiag ▸ b.isUnit)
  let u (i : Fin r) := Units.map (Pi.evalMonoidHom (fun _ : Fin r => E) i) a
  refine kpWeylDiscriminantFactor_pow_eq_of_split g hn hg w⁻¹ u (Units.ext ?_)
  simp only [inv_inv, diagonalUnits_val, u, Units.coe_map, Pi.evalMonoidHom_apply]
  exact hdiag.trans (congrArg Matrix.diagonal ha.symm)

end LocalField

section Cover

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- The integral unit orbital identity in odd degree for elements with coprime powers
tending to the identity and regular semisimple `n`-th power. -/
theorem kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime_of_odd
    (hn : (n : F) ≠ 0) (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1) (hodd : Odd n)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hK : D.base.toSubgroup = integralSubgroup (Fin r) (FML.ringOfIntegers F))
    (ε : rootsOfUnity n F →* ℂˣ) (g : GeneralLinear r F)
    (hg : HasCoprimePowersTendingToOne n g) (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    KPHeckeIntegralIdentity _ kpIntegralUnitFunction (kpCoveredIntegralUnitFunction _ D ε) g
      (kpTwistedStarMap hn κ H c g) :=
  kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime hn κ H c D hK ε g hg
    (fun x hx => kpTwistedStarMap_eq_split_pow_of_odd hn hodd κ H c D ⟨x⁻¹ * g * x, hx⟩)
    (kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime g hnAbs hg hreg)

end Cover

end Langlands.KazhdanPatterson
