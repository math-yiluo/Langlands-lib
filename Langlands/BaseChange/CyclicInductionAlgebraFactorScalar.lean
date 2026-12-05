import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.CyclicInductionAlgebraFactorProduct
import Langlands.Global.HeckeCharacterFiniteOrder

/-!
# Central scalars in the cyclic induction transfer factor

The scalar transformation of the transfer factor extends to finite commutative
completion algebras. For a finite-order Hecke character, the factors at infinite
places are invariant under multiplication by squares of lower scalar units.
-/

noncomputable section

namespace Langlands.BaseChange

open _root_.Polynomial Module Langlands.JacquetLanglands
open scoped TensorProduct Langlands.TraceFormula.PlaceCompletion

universe u v

private theorem charpoly_unit_smul {R : Type*} [CommRing R] [Nontrivial R]
    {n : Type*} [Fintype n] [DecidableEq n] (z : Rˣ) (A : Matrix n n R) :
    ((z : R) • A).charpoly = A.charpoly.scaleRoots (z : R) := by
  have hz : C (z : R) * C (↑z⁻¹ : R) = (1 : R[X]) := by
    rw [← C_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, C_1]
  have hmatrix : Matrix.charmatrix ((z : R) • A) =
      C (z : R) • (Matrix.charmatrix A).map (fun p => p.comp (C (↑z⁻¹ : R) * X)) := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst j
      simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        sub_comp, X_comp, C_comp, C_mul]
      linear_combination (-X) * hz
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, neg_comp, C_comp, C_mul, mul_neg]
  have hcharpoly : ((z : R) • A).charpoly =
      C ((z : R) ^ Fintype.card n) * A.charpoly.comp (C (↑z⁻¹ : R) * X) := by
    rw [Matrix.charpoly, hmatrix, Matrix.det_smul, ← C_pow, Matrix.charpoly]
    congr 1
    exact (RingHom.map_det (Polynomial.compRingHom (C (↑z⁻¹ : R) * X))
      (Matrix.charmatrix A)).symm
  ext i
  rw [hcharpoly, coeff_C_mul, AuxiliaryTransfer.coeff_comp_C_mul_X, coeff_scaleRoots,
    Matrix.charpoly_natDegree_eq_dim]
  by_cases hi : i ≤ Fintype.card n
  · have hpow : z ^ Fintype.card n * z⁻¹ ^ i = z ^ (Fintype.card n - i) := by
      rw [inv_pow, ← pow_sub_mul_pow z hi, mul_assoc, mul_inv_cancel, mul_one]
    have hpow' := congrArg (fun t : Rˣ => (t : R)) hpow
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hpow'
    rw [← mul_assoc, hpow', mul_comm]
  · have hcoeff : A.charpoly.coeff i = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rwa [Matrix.charpoly_natDegree_eq_dim, ← not_le]
    rw [hcoeff, mul_zero, mul_zero, zero_mul]

private theorem scalar_mul_matrix {R : Type*} [CommRing R] {m : ℕ} (z : Rˣ)
    (γ : GeneralLinear m R) :
    (GeneralLinear.scalar z * γ).val = (z : R) • γ.val := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]

private theorem weylDiscriminantRing_scalar_mul {R : Type*} [CommRing R] {m : ℕ}
    (z : Rˣ) (γ : GeneralLinear m R) :
    AuxiliaryTransfer.weylDiscriminantRing (GeneralLinear.scalar z * γ) =
      AuxiliaryTransfer.weylDiscriminantRing γ := by
  have hinv : (GeneralLinear.scalar z * γ)⁻¹ = GeneralLinear.scalar z⁻¹ * γ⁻¹ := by
    rw [mul_inv_rev, ← map_inv, Matrix.GeneralLinearGroup.scalar_commute]
  have had : AuxiliaryTransfer.adMat (GeneralLinear.scalar z * γ) =
      AuxiliaryTransfer.adMat γ := by
    ext i j
    simp only [AuxiliaryTransfer.adMat, Matrix.of_apply, hinv, scalar_mul_matrix,
      Matrix.smul_apply, smul_eq_mul]
    congr 1
    calc
      ((z : R) * γ.val i.1 j.1) * ((↑z⁻¹ : R) * (γ⁻¹).val j.2 i.2) =
          ((z : R) * (↑z⁻¹ : R)) * (γ.val i.1 j.1 * (γ⁻¹).val j.2 i.2) := by ac_rfl
      _ = γ.val i.1 j.1 * (γ⁻¹).val j.2 i.2 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [AuxiliaryTransfer.weylDiscriminantRing, AuxiliaryTransfer.weylDiscriminantRing, had]

section Algebra

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E] {m d : ℕ}

private theorem scalar_val (c : Fˣ) :
    (GeneralLinear.scalar (n := m) (Units.map (algebraMap F E).toMonoidHom c)).val =
      algebraMap F (Matrix (Fin m) (Fin m) E) (c : F) := by
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

private theorem restriction_scalar (b : Basis (Fin d) F E) (c : Fˣ) :
    algebraRestrictionEmbedding b m (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c)) =
      GeneralLinear.scalar c := by
  apply Units.ext
  change algebraRestrictionMatrixAlgHom b m
      (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c)).val =
    (GeneralLinear.scalar c).val
  rw [scalar_val, AlgHom.commutes]
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

private theorem entrywiseAut_scalar (σ : E ≃ₐ[F] E) (c : Fˣ) :
    entrywiseAut σ m (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c)) =
      GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c) := by
  apply Units.ext
  ext i j
  rw [entrywiseAut_apply_apply]
  change σ ((GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c)).val i j) =
    (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c)).val i j
  rw [scalar_val]
  simp only [Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

private theorem cyclicAlgebraResultantProduct_scalar_mul [Nontrivial E] (σ : E ≃ₐ[F] E)
    (c : Fˣ) (γ : GeneralLinear m E) :
    cyclicAlgebraResultantProduct σ d
        (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c) * γ) =
      algebraMap F E (c : F) ^ (m * m * AuxiliaryTransfer.pairCount d) *
        cyclicAlgebraResultantProduct σ d γ := by
  rw [cyclicAlgebraResultantProduct, cyclicAlgebraResultantProduct, pow_mul,
    ← AuxiliaryTransfer.orderedPairProduct_mul_const]
  congr 1
  funext i j
  rw [map_mul, map_mul, entrywiseAut_scalar, entrywiseAut_scalar]
  let z : Eˣ := Units.map (algebraMap F E).toMonoidHom c
  let x := entrywiseAut (σ ^ (i : ℕ)) m γ
  let y := entrywiseAut (σ ^ (j : ℕ)) m γ
  change (GeneralLinear.scalar z * x).val.charpoly.resultant
      (GeneralLinear.scalar z * y).val.charpoly m m =
    (z : E) ^ (m * m) * x.val.charpoly.resultant y.val.charpoly m m
  rw [scalar_mul_matrix, scalar_mul_matrix, charpoly_unit_smul, charpoly_unit_smul]
  simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_scaleRoots]
    using Polynomial.resultant_scaleRoots x.val.charpoly y.val.charpoly (z : E)

/-- A lower scalar unit contributes its character value to the power given by
the total degree of the resultant product. -/
theorem algebraInductionTransferFactor_scalar_mul [Nontrivial E]
    (aF : F → ℝ) (b : Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ : E ≃ₐ[F] E)
    (e : E) (c : Fˣ) (γ : GeneralLinear m E) :
    algebraInductionTransferFactor aF b κ σ e
        (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c) * γ) =
      (κ c : ℂ) ^ (m * m * AuxiliaryTransfer.pairCount d) *
        algebraInductionTransferFactor aF b κ σ e γ := by
  let N := m * m * AuxiliaryTransfer.pairCount d
  have hphase : e * cyclicAlgebraResultantProduct σ d
        (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c) * γ) =
      (algebraMap F E (↑(c ^ N) : F) * e) * cyclicAlgebraResultantProduct σ d γ := by
    rw [cyclicAlgebraResultantProduct_scalar_mul, Units.val_pow_eq_pow_val, map_pow,
      mul_left_comm e, ← mul_assoc]
  calc
    _ = algebraInductionTransferFactor aF b κ σ (algebraMap F E (↑(c ^ N) : F) * e) γ := by
      rw [algebraInductionTransferFactor, algebraInductionTransferFactor, hphase]
      congr 1
      rw [algebraInductionDiscriminantRatio, algebraInductionDiscriminantRatio,
        map_mul, restriction_scalar, weylDiscriminant_scalar_mul, weylDiscriminantRing_scalar_mul]
    _ = _ := by
      rw [algebraInductionTransferFactor_scaleEigenvector, map_pow, Circle.coe_pow]

end Algebra

section InfinitePlaces

open NumberField Langlands.Global

variable {K : Type u} [Field K]

private theorem exists_pow_eq_infinite_square (w : Langlands.Global.InfinitePlace K)
    {n : ℕ} (hn : 0 < n)
    (z : (InfiniteCompletion K w)ˣ) : ∃ t : (InfiniteCompletion K w)ˣ, t ^ n = z * z := by
  suffices ∃ t : InfiniteCompletion K w,
      t ^ n = (↑(z * z) : InfiniteCompletion K w) by
    obtain ⟨t, ht⟩ := this
    have ht₀ : t ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn.ne'] at ht
      exact Units.ne_zero (z * z) ht.symm
    exact ⟨Units.mk0 t ht₀, Units.ext ht⟩
  rcases w.isReal_or_isComplex with hw | hw
  · let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let x := e (↑(z * z) : InfiniteCompletion K w)
    have hx : 0 ≤ x := by
      change 0 ≤ e (↑(z * z) : InfiniteCompletion K w)
      rw [Units.val_mul, map_mul]
      exact mul_self_nonneg _
    refine ⟨e.symm (x ^ (n⁻¹ : ℝ)), e.injective ?_⟩
    rw [map_pow, e.apply_symm_apply]
    exact Real.rpow_inv_natCast_pow hx hn.ne'
  · let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq
      (e (↑(z * z) : InfiniteCompletion K w)) hn
    refine ⟨e.symm t, e.injective ?_⟩
    rwa [map_pow, e.apply_symm_apply]

variable [NumberField K]

private theorem placeCharacter_infinite_square (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hfin : χ.HasFiniteOrder) (w : Langlands.Global.InfinitePlace K)
    (z : (placeCompletion K (.inl w))ˣ) :
    cyclicInductionPlaceCharacter χ hχ (.inl w) (z * z) = 1 := by
  obtain ⟨n, hn, hχn⟩ := hfin
  let z' : (InfiniteCompletion K w)ˣ := z
  obtain ⟨t, ht⟩ := exists_pow_eq_infinite_square w hn z'
  have hloc : χ.infiniteComponent w (z' * z') = 1 := by
    rw [← ht, map_pow]
    change χ (infiniteClassInclusion K w t) ^ n = 1
    simpa only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun, Pi.one_apply] using
      congrArg (fun η : HeckeCharacter K => η (infiniteClassInclusion K w t)) hχn
  apply Circle.ext
  change (χ.infiniteComponent w (z' * z') : ℂ) = (1 : ℂ)
  rw [hloc, Units.val_one]

variable {L : Type v} [Field L] [Algebra K L] {m d : ℕ}

/-- The place factor is invariant under squares of lower scalar units at infinity. -/
theorem cyclicInductionPlaceFactor_infinite_square_mul (b : Basis (Fin d) K L)
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (hfin : χ.HasFiniteOrder) (σ : L ≃ₐ[K] L)
    (e : L) (w : Langlands.Global.InfinitePlace K) (z : (placeCompletion K (.inl w))ˣ)
    (γ : GeneralLinear m (placeCompletion K (.inl w) ⊗[K] L)) :
    cyclicInductionPlaceFactor b χ hχ σ e (.inl w)
        (GeneralLinear.scalar (Units.map
          (algebraMap (placeCompletion K (.inl w)) (placeCompletion K (.inl w) ⊗[K] L)).toMonoidHom
          (z * z)) * γ) =
      cyclicInductionPlaceFactor b χ hχ σ e (.inl w) γ := by
  simp only [cyclicInductionPlaceFactor, algebraInductionTransferFactor_scalar_mul,
    placeCharacter_infinite_square χ hχ hfin, Circle.coe_one, one_pow, one_mul]

end InfinitePlaces

/-- Central-scalar covariance over finite algebras and square invariance for the
archimedean factors of a finite-order unitary Hecke character. -/
def CyclicInductionAlgebraFactorScalarStatement : Prop :=
  (∀ (F : Type u) [Field F] (E : Type v) [CommRing E] [Algebra F E] [Nontrivial E]
    (d m : ℕ) (aF : F → ℝ) (b : Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (σ : E ≃ₐ[F] E) (e : E) (c : Fˣ) (γ : GeneralLinear m E),
    algebraInductionTransferFactor aF b κ σ e
        (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom c) * γ) =
      (κ c : ℂ) ^ (m * m * AuxiliaryTransfer.pairCount d) *
        algebraInductionTransferFactor aF b κ σ e γ) ∧
  (∀ (K : Type u) [Field K] [NumberField K] (L : Type v) [Field L] [Algebra K L]
    (d m : ℕ) (b : Basis (Fin d) K L) (χ : Langlands.Global.HeckeCharacter K)
    (hχ : χ.IsUnitary), χ.HasFiniteOrder →
    ∀ (σ : L ≃ₐ[K] L) (e : L) (w : Langlands.Global.InfinitePlace K)
      (z : (Langlands.Global.placeCompletion K (.inl w))ˣ)
      (γ : GeneralLinear m (Langlands.Global.placeCompletion K (.inl w) ⊗[K] L)),
      let B := Langlands.Global.placeCompletion K (.inl w)
      cyclicInductionPlaceFactor b χ hχ σ e (.inl w)
          (GeneralLinear.scalar (Units.map (algebraMap B (B ⊗[K] L)).toMonoidHom (z * z)) * γ) =
        cyclicInductionPlaceFactor b χ hχ σ e (.inl w) γ)

theorem cyclicInductionAlgebraFactorScalar : CyclicInductionAlgebraFactorScalarStatement.{u, v} := by
  constructor
  · intro F _ E _ _ _ d m aF b κ σ e c γ
    exact algebraInductionTransferFactor_scalar_mul aF b κ σ e c γ
  · intro K _ _ L _ _ d m b χ hχ hfin σ e w z γ
    exact cyclicInductionPlaceFactor_infinite_square_mul b χ hχ hfin σ e w z γ

end Langlands.BaseChange
