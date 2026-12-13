import Langlands.Covering.KazhdanPatterson.KPCoprimePowerDiscriminant
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.KTheory.HilbertNormResidueQuadraticProof
import Langlands.KTheory.HilbertNormResidueTameProof

/-! # The quadratic star sign for coprime powers tending to one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter _root_.Polynomial LocalField LocalClassField ValuativeRel
open ClassFieldTheory.Local KTheory
open GeneralLinear (determinant)
open GeneralLinearGroup (integralSubgroup)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

/-- In even degree, a unit of coprime residue order has unit sum with one
if two is a valuation unit. -/
theorem valuation_one_add_eq_one_of_even {F Γ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {n : ℕ} {x : F}
    (hx : HasCoprimeResidueOrder v n x) (he : Even n) (h₂ : v (2 : F) = 1) :
    v (1 + x) = 1 := by
  by_cases h : x = 1
  · simpa [h, one_add_one_eq_two] using h₂
  obtain ⟨hu, m, _, hnm, hm⟩ := hx
  have hpow := valuation_one_sub_pow_eq_of_coprime v hu
    (show v ((2 : ℕ) : F) = 1 from h₂) (hnm.coprime_dvd_left he.two_dvd) hm
  rw [show (1 - x ^ 2) = (1 - x) * (1 + x) by ring, map_mul] at hpow
  exact mul_left_cancel₀ ((map_ne_zero v).2 (sub_ne_zero.mpr (Ne.symm h)))
    (hpow.trans (mul_one _).symm)

/-- Every sum of two entries of the family, including a repeated entry, has norm one. -/
def HasUnitPairwiseSums {ι E : Type*} [NormedField E] (d : ι → E) : Prop :=
  ∀ i j, ‖d i + d j‖ = 1

section TameUnits

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem residue_natCast_ne_zero_of_valuation_eq_one {m : ℕ}
    (hm : valuation F (m : F) = 1) : (m : 𝓀[F]) ≠ 0 := by
  have hu : IsUnit (m : 𝒪[F]) :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).2 (by simpa only [map_natCast] using hm)
  simpa only [map_natCast] using (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu

/-- The tame Hilbert norm-residue symbol is trivial on pairs of valuation units. -/
theorem hilbertNormResidue_eq_one_of_valuation_eq_one {n : ℕ} [NeZero n]
    (hn : valuation F (n : F) = 1) (hζ : (primitiveRoots n F).Nonempty)
    {a b : Fˣ} (ha : valuation F (a : F) = 1) (hb : valuation F (b : F) = 1) :
    hilbertNormResidue hζ a b = 1 := by
  let v := discreteLocalValuation F
  let A (x : Fˣ) (hx : valuation F (x : F) = 1) : v.valuationSubring.unitGroup :=
    ⟨x, (Valuation.mem_unitGroup_iff F v _).2 (by
      change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (valuation F (x : F)) = 1
      rw [hx, map_one])⟩
  rw [hilbertNormResidue_tame (residue_natCast_ne_zero_of_valuation_eq_one hn) hζ]
  change tameResiduePower _ _ ((Units.map _ (tameSymbol v (A a ha) (A b hb)))⁻¹) = 1
  rw [tameSymbol_unitGroup_unitGroup, map_one, inv_one, map_one]

end TameUnits

section LocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The quadratic Hilbert symbol is trivial on two valuation units when two is a unit. -/
theorem hilbertSymbol_eq_one_of_valuation_eq_one [NeZero (2 : F)]
    (h₂ : valuation F (2 : F) = 1) {a b : Fˣ}
    (ha : valuation F (a : F) = 1) (hb : valuation F (b : F) = 1) :
    hilbertSymbol F a b = 1 := by
  have hchar : ringChar F ≠ 2 := by
    intro h
    exact two_ne_zero ((CharP.cast_eq_zero_iff F (ringChar F) 2).2 (by rw [h]))
  have hζ : (primitiveRoots 2 F).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one (ringChar F) hchar)⟩
  have h := hilbertNormResidue_quadratic hζ a b
  rw [hilbertNormResidue_eq_one_of_valuation_eq_one (n := 2) h₂ hζ ha hb] at h
  rcases hilbertSymbol_eq_one_or a b with h₁ | h₁
  · exact h₁
  · rw [h₁] at h
    have hneg : (1 : F) = -1 := by simpa using h
    exact (two_ne_zero (show (2 : F) = 0 by
      simpa only [one_add_one_eq_two, neg_add_cancel] using congrArg (· + (1 : F)) hneg)).elim

local instance starSignBaseNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F

private theorem base_norm_eq_one_iff (x : F) : ‖x‖ = 1 ↔ valuation F x = 1 := by
  rw [← norm_one (α := F), ← map_one (valuation F), le_antisymm_iff, le_antisymm_iff,
    LocalGalois.localNormedField_le, LocalGalois.localNormedField_le]

private theorem extension_valuation_eq_one_iff {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] (x : E) :
    letI := FiniteExtension.normedField F E
    letI := FiniteExtension.valuativeRel F E
    valuation E x = 1 ↔ ‖x‖ = 1 := by
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.ultrametric F E
  let v := NormedField.valuation (K := E)
  let : v.Compatible := ⟨fun _ _ => Iff.rfl⟩
  rw [← map_one (valuation E), ← norm_one (α := E), le_antisymm_iff, le_antisymm_iff,
    ← Valuation.vle_iff_le (valuation E), ← Valuation.vle_iff_le (valuation E),
    Valuation.vle_iff_le v, Valuation.vle_iff_le v]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem map_kpRootSumDiscriminant {E : Type} [Field E] (φ : F →+* E)
    {r : ℕ} (g : Matrix (Fin r) (Fin r) F) :
    φ (kpRootSumDiscriminant g) = kpRootSumDiscriminant (g.map φ) := by
  rw [kpRootSumDiscriminant, kpRootSumDiscriminant, RingHom.map_det]
  congr 1
  ext p q
  change φ (kpSkewDerivationMatrix g p q) = _
  simp only [kpSkewDerivationMatrix, Matrix.map_apply]
  split_ifs <;> simp

set_option maxHeartbeats 600000 in
private theorem kpStarSignFactor_eq_one_of_split {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [NeZero (2 : F)] {r : ℕ}
    (h₂ : valuation F (2 : F) = 1) (χ P : F[X]) (hχ₀ : χ ≠ 0)
    (hP : Irreducible P) (hPχ : P ∣ χ) (d : Fin r → Eˣ)
    (hχ : χ.map (algebraMap F E) = ∏ j, (X - C (d j : E)))
    (hSum : letI := FiniteExtension.normedField F E
      HasUnitPairwiseSums fun i => (d i : E)) :
    kpStarSignFactor r χ P = 1 := by
  classical
  let := FiniteExtension.normedField F E
  let := FiniteExtension.normedAlgebra F E
  have hχsplit : (χ.map (algebraMap F E)).Splits := by
    rw [hχ]
    exact Splits.prod fun j _ => Splits.X_sub_C _
  have hPdvd := _root_.Polynomial.map_dvd (algebraMap F E) hPχ
  have hPsplit := hχsplit.of_dvd (_root_.Polynomial.map_ne_zero hχ₀) hPdvd
  obtain ⟨z, hz⟩ := hPsplit.exists_eval_eq_zero (by
    rw [degree_map_eq_of_injective (algebraMap F E).injective]
    exact (degree_pos_of_irreducible hP).ne')
  have hzχ : (χ.map (algebraMap F E)).eval z = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero hPdvd hz
  rw [hχ, eval_prod, Finset.prod_eq_zero_iff] at hzχ
  obtain ⟨i, _, hi⟩ := hzχ
  have hi' : z = (d i : E) := by simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hi
  have hi₀ : P.eval₂ (algebraMap F E) (d i : E) = 0 := by
    rw [eval₂_eq_eval_map, ← hi']
    exact hz
  let L := AdjoinRoot P
  let _ : Fact (Irreducible P) := ⟨hP⟩
  let _ : FiniteDimensional F L := (AdjoinRoot.powerBasis hP.ne_zero).finite
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  let := FiniteExtension.isLocalField F L
  have : NeZero (2 : L) :=
    ⟨fun h => two_ne_zero ((algebraMap F L).injective (by rw [map_ofNat, map_zero]; exact h))⟩
  let e : L →ₐ[F] E := AdjoinRoot.liftAlgHom P (Algebra.ofId F E) (d i : E) hi₀
  let x : L := AdjoinRoot.root P
  let y : L := (-1) ^ r * aeval (-x) χ / (2 * x)
  have he (u : L) : ‖e u‖ = ‖u‖ := by
    change spectralNorm F E (e u) = spectralNorm F L u
    rw [spectralNorm, minpoly.algHom_eq e e.injective, ← spectralNorm]
  have hx : e x = (d i : E) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hy : e y = (-1) ^ r * aeval (-(d i : E)) χ / (2 * (d i : E)) := by
    dsimp only [y]
    rw [map_div₀, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply, map_neg,
      map_mul, map_ofNat, hx]
  have h₂F := (base_norm_eq_one_iff (2 : F)).2 h₂
  have h₂E : ‖(2 : E)‖ = 1 := by rw [← map_ofNat (algebraMap F E), norm_algebraMap', h₂F]
  have hUnit : ‖(d i : E)‖ = 1 := by
    have h := hSum i i
    change ‖(d i : E) + d i‖ = 1 at h
    rwa [← two_mul, norm_mul, h₂E, one_mul] at h
  have h₂L : valuation L (2 : L) = 1 := by
    apply (extension_valuation_eq_one_iff (F := F) (2 : L)).2
    rw [← he, map_ofNat, h₂E]
  have hEval : ‖aeval (-(d i : E)) χ‖ = 1 := by
    rw [aeval_def, eval₂_eq_eval_map, hχ, eval_prod, norm_prod]
    apply Finset.prod_eq_one
    intro j _
    rw [eval_sub, eval_X, eval_C, show -(d i : E) - (d j : E) = -((d i : E) + d j) by ring,
      norm_neg]
    exact hSum i j
  have vx : valuation L x = 1 := (extension_valuation_eq_one_iff (F := F) x).2
    (by rw [← he, hx, hUnit])
  have vy : valuation L y = 1 := (extension_valuation_eq_one_iff (F := F) y).2 (by
    rw [← he, hy, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
      h₂E, hUnit, hEval, one_mul, div_one])
  have hx₀ : x ≠ 0 := (map_ne_zero (valuation L)).1 (vx.symm ▸ one_ne_zero)
  have hy₀ : y ≠ 0 := (map_ne_zero (valuation L)).1 (vy.symm ▸ one_ne_zero)
  rw [kpStarSignFactor, dite_eq_left hP]
  change (if h : x ≠ 0 ∧ y ≠ 0 then
    hilbertSymbol L (Units.mk0 x h.1) (Units.mk0 y h.2) else 1) = _
  rw [dite_eq_left ⟨hx₀, hy₀⟩]
  exact hilbertSymbol_eq_one_of_valuation_eq_one h₂L vx vy

set_option maxHeartbeats 600000 in
private theorem kpStarSign_eq_one_of_split {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [NeZero (2 : F)] {r : ℕ} (g : GeneralLinear r F)
    (h₂ : valuation F (2 : F) = 1) (h : GeneralLinear r E) (d : Fin r → Eˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) g * h = diagonalUnits d)
    (hSum : letI := FiniteExtension.normedField F E
      HasUnitPairwiseSums fun i => (d i : E)) :
    kpStarSign g = 1 := by
  classical
  let := FiniteExtension.normedField F E
  let := FiniteExtension.normedAlgebra F E
  let χ := g.val.charpoly
  let R := kpRootSumDiscriminant g.val
  have : NeZero (2 : E) :=
    ⟨fun hz => two_ne_zero ((algebraMap F E).injective (by rw [map_ofNat, map_zero]; exact hz))⟩
  have hχ : χ.map (algebraMap F E) = ∏ j, (X - C (d j : E)) := by
    dsimp only [χ]
    rw [← Matrix.charpoly_map]
    change (Matrix.GeneralLinearGroup.map (algebraMap F E) g).val.charpoly = _
    rw [← BaseChange.charpoly_conj h, hd, diagonalUnits_val, Matrix.charpoly_diagonal]
  have hR : algebraMap F E R = ∏ p : KPIndexPair r, ((d p.1.1 : E) + d p.1.2) := by
    dsimp only [R]
    rw [map_kpRootSumDiscriminant]
    change kpRootSumDiscriminant (Matrix.GeneralLinearGroup.map (algebraMap F E) g).val = _
    rw [← kpRootSumDiscriminant_conj h, hd, diagonalUnits_val, kpRootSumDiscriminant_diagonal]
  have hRv : valuation F R = 1 := (base_norm_eq_one_iff R).mp (by
    rw [← norm_algebraMap' E R, hR, norm_prod]
    exact Finset.prod_eq_one fun p _ => hSum p.1.1 p.1.2)
  have hR₀ : R ≠ 0 := (map_ne_zero (valuation F)).1 (hRv.symm ▸ one_ne_zero)
  change ((UniqueFactorizationMonoid.normalizedFactors χ).map (kpStarSignFactor r χ)).prod *
    (if hz : R ≠ 0 then hilbertSymbol F (-1) (Units.mk0 R hz) else 1) = 1
  rw [dite_eq_left hR₀, hilbertSymbol_eq_one_of_valuation_eq_one h₂ _ hRv, mul_one]
  · apply Multiset.prod_eq_one
    intro s hs
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hs
    exact kpStarSignFactor_eq_one_of_split h₂ χ P (Matrix.charpoly_monic _).ne_zero
      (UniqueFactorizationMonoid.prime_of_normalized_factor _ hP).irreducible
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP) d hχ hSum
  · change valuation F (-1 : F) = 1
    rw [Valuation.map_neg, map_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_diagonalUnits_of_regular_pow {r n : ℕ} (g : GeneralLinear r F)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    let E := (g ^ n).val.charpoly.SplittingField
    ∃ (h : GeneralLinear r E) (d : Fin r → Eˣ),
      h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) g * h = diagonalUnits d := by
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
  obtain ⟨w, d, hd, hw⟩ := BaseChange.WeylTorus.exists_mul_eq_diagonal_mul _ hsep hsplit
  let b := w * φ g * w⁻¹
  have hbpow : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (g ^ n) * w⁻¹ by
      rw [map_pow φ]
      exact conj_pow (a := w) (b := φ g) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hcomm : b.val * Matrix.diagonal d = Matrix.diagonal d * b.val := by
    rw [← hbpow]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have hdiag : b.val = Matrix.diagonal b.val.diag :=
    BaseChange.WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
  obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp (hdiag ▸ b.isUnit)
  let u (i : Fin r) := Units.map (Pi.evalMonoidHom (fun _ : Fin r => E) i) a
  refine ⟨w⁻¹, u, Units.ext ?_⟩
  simp only [inv_inv, diagonalUnits_val, u, Units.coe_map, Pi.evalMonoidHom_apply]
  exact hdiag.trans (congrArg Matrix.diagonal ha.symm)

/-- In even degree the Kazhdan–Patterson star sign is one when coprime powers tend to the
identity, two is a valuation unit, and the `n`-th power is regular semisimple. -/
theorem kpStarSign_eq_one_of_tendsto_coprime [NeZero (2 : F)] {r n : ℕ}
    (g : GeneralLinear r F) (h₂ : valuation F (2 : F) = 1) (he : Even n)
    (hg : HasCoprimePowersTendingToOne n g)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) : kpStarSign g = 1 := by
  classical
  let E := (g ^ n).val.charpoly.SplittingField
  let := FiniteExtension.normedField F E
  let := FiniteExtension.normedAlgebra F E
  let := FiniteExtension.ultrametric F E
  let φ : GeneralLinear r F →* GeneralLinear r E := Matrix.GeneralLinearGroup.map (algebraMap F E)
  obtain ⟨h, d, hd⟩ := exists_diagonalUnits_of_regular_pow g hreg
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
  have hUnit (i : Fin r) : ‖(d i : E)‖ = 1 :=
    congrArg NNReal.toReal (hasCoprimeResidueOrder_of_tendsto hq hnq (hEval i)).1
  have h₂E : ‖(2 : E)‖ = 1 := by
    rw [← map_ofNat (algebraMap F E), norm_algebraMap', (base_norm_eq_one_iff _).2 h₂]
  have hSum : HasUnitPairwiseSums fun i => (d i : E) := by
    intro i j
    have hRatio : Tendsto (fun k : ℕ => ((d i : E) / d j) ^ (q ^ k)) atTop (𝓝 1) := by
      have hT : Tendsto (fun k : ℕ => (d i : E) ^ (q ^ k) / (d j : E) ^ (q ^ k))
          atTop (𝓝 ((1 : E) / 1)) := (hEval i).div (hEval j) one_ne_zero
      simpa only [← div_pow, div_one] using hT
    have hAdd : ‖1 + (d i : E) / d j‖ = 1 :=
      congrArg NNReal.toReal (valuation_one_add_eq_one_of_even _
        (hasCoprimeResidueOrder_of_tendsto hq hnq hRatio) he (NNReal.eq h₂E))
    rw [show (d i : E) + d j = (1 + (d i : E) / d j) * d j by
      rw [add_mul, one_mul, div_mul_cancel₀ _ (d j).ne_zero, add_comm],
      norm_mul, hAdd, hUnit, one_mul]
  exact kpStarSign_eq_one_of_split g h₂ h d hd hSum

private theorem valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one {x : F}
    (hx : residueNormalizedAbsoluteValue F x = 1) : valuation F x = 1 := by
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  have he : residueNormalizedAbsoluteValue F x = residueNormalizedAbsoluteValue F 1 :=
    hx.trans (map_one _).symm
  change (WithZeroMulInt.toNNReal hq.ne_zero (discreteLocalValuation F x) : ℝ) =
    (WithZeroMulInt.toNNReal hq.ne_zero (discreteLocalValuation F 1) : ℝ) at he
  rw [NNReal.coe_inj, (WithZeroMulInt.toNNReal_strictMono hq).injective.eq_iff] at he
  rw [← map_one (valuation F)]
  exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).injective he

private theorem valuation_two_eq_one_of_even {n : ℕ} (he : Even n)
    (hn : valuation F (n : F) = 1) : valuation F (2 : F) = 1 := by
  have hn' := residue_natCast_ne_zero_of_valuation_eq_one hn
  obtain ⟨k, hk⟩ := he
  rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hn'
  have h₂ : (2 : 𝓀[F]) ≠ 0 := fun h => hn' (by rw [h, zero_mul])
  have hu : IsUnit (2 : 𝒪[F]) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
    rwa [map_ofNat])
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).1 hu

/-- The integral unit orbital identity in even degree for coprime powers tending to
the identity, a tame Hilbert pairing or its inverse, and regular semisimple `n`-th power. -/
theorem kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime_of_even {r n : ℕ} [NeZero n]
    (hn : (n : F) ≠ 0) (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1) (he : Even n)
    (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hK : D.base.toSubgroup = integralSubgroup (Fin r) (FML.ringOfIntegers F))
    (ε : rootsOfUnity n F →* ℂˣ) (g : GeneralLinear r F)
    (hg : HasCoprimePowersTendingToOne n g)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    KPHeckeIntegralIdentity _ kpIntegralUnitFunction (kpCoveredIntegralUnitFunction _ D ε) g
      (kpTwistedStarMap hn κ H c g) := by
  let σ := κ.pointwiseMul (determinantTwist H c)
  have hnV := valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one hnAbs
  have h₂ := valuation_two_eq_one_of_even he hnV
  have : NeZero (2 : F) := ⟨(map_ne_zero (valuation F)).1 (h₂.symm ▸ one_ne_zero)⟩
  have hSign := kpStarSign_eq_one_of_tendsto_coprime g h₂ he hg hreg
  refine kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime hn κ H c D hK ε g hg
    (fun x hx => ?_) (kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime g hnAbs hg hreg)
  let k : D.base := ⟨x⁻¹ * g * x, hx⟩
  let a := determinant k.val
  have hKv : k.val ∈ integralSubgroup (Fin r) (FML.ringOfIntegers F) := hK ▸ k.property
  have ha : valuation F (a : F) = 1 := (mem_unitGroup_iff_valuation a).1
    ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup _ hKv))
  have hNR := hilbertNormResidue_eq_one_of_valuation_eq_one hnV hζ ha ha
  have hHH : H a a = 1 := by
    rcases hH with hH | hH
    · rw [hH]
      exact hNR
    · rw [hH]
      change (hilbertNormResidue hζ a a)⁻¹ = 1
      rw [hNR, inv_one]
  have hA (b : rootsOfUnity n F) : b ^ n = 1 := Subtype.ext b.property
  change kpTwistedStarMap hn κ H c k.val = D.lift (k ^ n)
  rw [kpTwistedStarMap, kpDeterminantStarCorrection, show determinant k.val = a from rfl, hHH,
    one_zpow, map_one, one_mul, kpStarMap, dite_eq_left he]
  change inl σ (kpSignRootOfUnity he (kpStarSign (x⁻¹ * g * x))) *
    kpNthPowerLift σ n k.val = D.lift (k ^ n)
  rw [kpStarSign_conj, hSign, map_one, map_one, one_mul, map_pow,
    pow_eq_kpNthPowerLift σ hA, D.projects]

end LocalField

end Langlands.KazhdanPatterson
