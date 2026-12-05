import Langlands.BaseChange.AuxiliaryWeylIntegral
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.CyclicInductionAlgebraRestrictionGeometry
import Langlands.BaseChange.CyclicInductionGaloisConjugacy

/-! # Covariance of the cyclic induction factor over a finite algebra -/

noncomputable section

namespace Langlands.BaseChange

open _root_.Polynomial Module
open scoped TensorProduct

universe u v w

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E] {m d : ℕ}

private def charpolyResultantRing (x y : GeneralLinear m E) : E :=
  Polynomial.resultant x.val.charpoly y.val.charpoly m m

private theorem charpolyResultantRing_entrywiseAut (σ : E ≃ₐ[F] E)
    (x y : GeneralLinear m E) :
    charpolyResultantRing (entrywiseAut σ m x) (entrywiseAut σ m y) =
      σ (charpolyResultantRing x y) := by
  change Polynomial.resultant (x.val.map σ.toRingHom).charpoly
    (y.val.map σ.toRingHom).charpoly m m = _
  rw [Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.resultant_map_map]
  rfl

/-- The product of resultants for distinct conjugate positions in the cyclic list. -/
def cyclicAlgebraResultantProduct (σ : E ≃ₐ[F] E) (d : ℕ) (γ : GeneralLinear m E) : E :=
  orderedPairProduct fun (i j : Fin d) =>
    charpolyResultantRing (entrywiseAut (σ ^ (i : ℕ)) m γ) (entrywiseAut (σ ^ (j : ℕ)) m γ)

theorem cyclicAlgebraResultantProduct_map_generator {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E) :
    σ (cyclicAlgebraResultantProduct σ d γ) =
      (-1 : E) ^ (m * (d - 1)) * cyclicAlgebraResultantProduct σ d γ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hσ.pos.ne'
  let x (i : Fin (n + 1)) := entrywiseAut (σ ^ i.val) m γ
  let R (i j : Fin (n + 1)) := charpolyResultantRing (x i) (x j)
  have hs (i : Fin n) : entrywiseAut σ m (x i.castSucc) = x i.succ := by
    simp only [x, ← entrywiseAut_mul_apply, Fin.val_castSucc, Fin.val_succ, pow_succ']
  have hl : entrywiseAut σ m (x (Fin.last n)) = x 0 := by
    simp only [x, ← entrywiseAut_mul_apply, Fin.val_last, Fin.val_zero, pow_zero]
    rw [← pow_succ', hσ.pow_eq_one]
  have hBoth (i j : Fin n) : σ (R i.castSucc j.castSucc) = R i.succ j.succ := by
    change σ (charpolyResultantRing _ _) = _
    rw [← charpolyResultantRing_entrywiseAut, hs, hs]
  have hLast (i : Fin n) : σ (R i.castSucc (Fin.last n)) = R i.succ 0 := by
    change σ (charpolyResultantRing _ _) = _
    rw [← charpolyResultantRing_entrywiseAut, hs, hl]
  have hSwap (i : Fin n) : R i.succ 0 = (-1 : E) ^ (m * m) * R 0 i.succ :=
    Polynomial.resultant_comm _ _ _ _
  have hparity : (-1 : E) ^ (m * m) = (-1) ^ m := by
    rcases Nat.even_or_odd m with hm | hm
    · rw [(hm.mul_right _).neg_one_pow, hm.neg_one_pow]
    · rw [(hm.mul hm).neg_one_pow, hm.neg_one_pow]
  change σ (orderedPairProduct R) = (-1 : E) ^ (m * n) * orderedPairProduct R
  calc
    _ = orderedPairProduct (fun i j => R i.succ j.succ) * ∏ i : Fin n, R i.succ 0 := by
      rw [orderedPairProduct_dropLast R]
      simp only [orderedPairProduct, map_mul, map_prod, hBoth, hLast]
    _ = _ := by
      rw [orderedPairProduct_dropFirst R]
      simp_rw [hSwap, Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hparity, ← pow_mul]
      ac_rfl

private theorem cyclicAlgebraResultantProduct_entrywiseAut {σ : E ≃ₐ[F] E}
    (γ : GeneralLinear m E) :
    cyclicAlgebraResultantProduct σ d (entrywiseAut σ m γ) =
      σ (cyclicAlgebraResultantProduct σ d γ) := by
  have h (i : Fin d) :
      entrywiseAut σ m (entrywiseAut (σ ^ (i : ℕ)) m γ) =
        entrywiseAut (σ ^ (i : ℕ)) m (entrywiseAut σ m γ) := by
    rw [← entrywiseAut_mul_apply, ← entrywiseAut_mul_apply,
      ((Commute.refl σ).pow_right (i : ℕ)).eq]
  unfold cyclicAlgebraResultantProduct orderedPairProduct
  simp only [map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j _ => by rw [← h i, ← h j, charpolyResultantRing_entrywiseAut]

private theorem cyclicAlgebraResultantProduct_entrywiseAut_pow {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E) (k : ℕ) :
    cyclicAlgebraResultantProduct σ d (entrywiseAut (σ ^ k) m γ) =
      algebraMap F E (↑(inductionSign (F := F) m d ^ k) : F) *
        cyclicAlgebraResultantProduct σ d γ := by
  induction k with
  | zero => simp [entrywiseAut_one_apply]
  | succ k ih =>
    rw [pow_succ' σ, entrywiseAut_mul_apply, cyclicAlgebraResultantProduct_entrywiseAut,
      cyclicAlgebraResultantProduct_map_generator hσ, ih, pow_succ', Units.val_mul,
      map_mul, mul_assoc]
    simp [inductionSign]

open Classical in
private def algebraUnitPhase (κ : Fˣ →* Circle) (z : E) : ℂ :=
  if h : ∃ a : Fˣ, algebraMap F E (a : F) = z then (κ h.choose : ℂ) else 0

private theorem algebraUnitPhase_algebraMap [Nontrivial E] (κ : Fˣ →* Circle) (a : Fˣ) :
    algebraUnitPhase κ (algebraMap F E (a : F)) = (κ a : ℂ) := by
  have h : ∃ t : Fˣ, algebraMap F E (t : F) = algebraMap F E (a : F) := ⟨a, rfl⟩
  have ha : h.choose = a := Units.ext ((algebraMap F E).injective h.choose_spec)
  rw [algebraUnitPhase, dite_eq_left h, ha]

private theorem algebraUnitPhase_mul [Nontrivial E] (κ : Fˣ →* Circle) (s : Fˣ) (z : E) :
    algebraUnitPhase κ (algebraMap F E (s : F) * z) = (κ s : ℂ) * algebraUnitPhase κ z := by
  by_cases h : ∃ a : Fˣ, algebraMap F E (a : F) = z
  · obtain ⟨a, rfl⟩ := h
    rw [← map_mul, ← Units.val_mul, algebraUnitPhase_algebraMap, algebraUnitPhase_algebraMap,
      map_mul, Circle.coe_mul]
  · have hs : ¬ ∃ a : Fˣ, algebraMap F E (a : F) = algebraMap F E (s : F) * z := by
      rintro ⟨a, ha⟩
      apply h
      refine ⟨s⁻¹ * a, ?_⟩
      rw [Units.val_mul, map_mul, ha, ← mul_assoc, ← map_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, map_one, one_mul]
    rw [algebraUnitPhase, dite_eq_right hs, algebraUnitPhase, dite_eq_right h, mul_zero]

/-- The discriminant ratio in the transfer factor, with the upper absolute value
implemented by the algebra norm followed by the lower absolute value. -/
def algebraInductionDiscriminantRatio (aF : F → ℝ) (b : Basis (Fin d) F E)
    (γ : GeneralLinear m E) : ℝ :=
  Real.sqrt (aF (weylDiscriminant (algebraRestrictionEmbedding b m γ))) /
    Real.sqrt (aF (Algebra.norm F (AuxiliaryTransfer.weylDiscriminantRing γ)))

/-- The cyclic induction factor for a finite completion algebra. -/
def algebraInductionTransferFactor (aF : F → ℝ) (b : Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (σ : E ≃ₐ[F] E) (e₀ : E) (γ : GeneralLinear m E) : ℂ :=
  (algebraInductionDiscriminantRatio aF b γ : ℂ) *
    algebraUnitPhase κ (e₀ * cyclicAlgebraResultantProduct σ d γ)

private theorem algebraInductionDiscriminantRatio_entrywiseAut (aF : F → ℝ)
    (b : Basis (Fin d) F E) (σ : E ≃ₐ[F] E) (γ : GeneralLinear m E) :
    algebraInductionDiscriminantRatio aF b (entrywiseAut σ m γ) =
      algebraInductionDiscriminantRatio aF b γ := by
  have hD : AuxiliaryTransfer.weylDiscriminantRing (entrywiseAut σ m γ) =
      σ (AuxiliaryTransfer.weylDiscriminantRing γ) :=
    (AuxiliaryTransfer.map_weylDiscriminantRing σ.toRingHom γ).symm
  rw [algebraInductionDiscriminantRatio, algebraInductionDiscriminantRatio,
    algebraRestrictionEmbedding_entrywiseAut, weylDiscriminant_conj, hD,
    Algebra.norm_eq_of_algEquiv]

/-- Covariance for powers of the generator of the cyclic algebra. -/
theorem algebraInductionTransferFactor_entrywiseAut_pow [Nontrivial E]
    (aF : F → ℝ) (b : Basis (Fin d) F E) (κ : Fˣ →* Circle)
    {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d) (e₀ : E) (γ : GeneralLinear m E) (k : ℕ) :
    algebraInductionTransferFactor aF b κ σ e₀ (entrywiseAut (σ ^ k) m γ) =
      (κ (inductionSign (F := F) m d ^ k) : ℂ) * algebraInductionTransferFactor aF b κ σ e₀ γ := by
  rw [algebraInductionTransferFactor, algebraInductionTransferFactor,
    algebraInductionDiscriminantRatio_entrywiseAut,
    cyclicAlgebraResultantProduct_entrywiseAut_pow hσ, mul_left_comm e₀, algebraUnitPhase_mul]
  ac_rfl

theorem algebraInductionTransferFactor_scaleEigenvector [Nontrivial E]
    (aF : F → ℝ) (b : Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ : E ≃ₐ[F] E)
    (e₀ : E) (s : Fˣ) (γ : GeneralLinear m E) :
    algebraInductionTransferFactor aF b κ σ (algebraMap F E (s : F) * e₀) γ =
      (κ s : ℂ) * algebraInductionTransferFactor aF b κ σ e₀ γ := by
  rw [algebraInductionTransferFactor, algebraInductionTransferFactor,
    mul_assoc, algebraUnitPhase_mul]
  ac_rfl

section Field

variable {L : Type v} [Field L] [Algebra F L]

theorem cyclicAlgebraResultantProduct_eq_cyclicResultantProduct
    (σ : L ≃ₐ[F] L) (γ : GeneralLinear m L) :
    cyclicAlgebraResultantProduct σ d γ = cyclicResultantProduct σ d γ := by
  unfold cyclicAlgebraResultantProduct orderedPairProduct cyclicResultantProduct
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  unfold charpolyResultantRing charpolyResultant
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem algebraInductionTransferFactor_eq_inductionTransferFactor
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (b : Basis (Fin d) F L) (κ : Fˣ →* Circle) (σ : L ≃ₐ[F] L) (e₀ : L)
    (γ : GeneralLinear m L) :
    algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F) b κ σ e₀ γ =
      inductionTransferFactor b κ σ e₀ γ := by
  unfold algebraInductionTransferFactor inductionTransferFactor
  congr 1
  · rw [algebraInductionDiscriminantRatio, inductionTransferFactorOne,
      algebraRestrictionEmbedding_eq_restrictionEmbedding, AuxiliaryTransfer.weylDiscriminant_eq_ring γ]
  · unfold algebraUnitPhase inductionTransferFactorTwo
    rw [cyclicAlgebraResultantProduct_eq_cyclicResultantProduct]

end Field

section Tensor

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [Field L] [Algebra K L]
  (B : Type w) [Field B] [Algebra K B]

private theorem det_tensorFactorAut (b : Basis (Fin d) K L) {σ : L ≃ₐ[K] L}
    (hσ : IsCyclicAlgebra σ d) :
    LinearMap.det (tensorFactorAut B σ).toLinearMap = (-1 : B) ^ (d - 1) := by
  let : Module.Finite K L := hσ.1
  have hlin : (tensorFactorAut B σ).toLinearMap = σ.toLinearMap.baseChange B := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a y
    rfl
  have hdet : LinearMap.det σ.toLinearMap = (-1 : K) ^ (d - 1) := by
    have h := det_restrictionGaloisMatrix (m := 1) hσ b
    change (LinearMap.toMatrix (restrictionColumnBasis (m := 1) b)
      (restrictionColumnBasis (m := 1) b) (coordinateFieldAut σ (Fin 1))).det = _ at h
    rw [LinearMap.det_toMatrix, coordinateFieldAut, LinearMap.det_pi] at h
    simpa only [Fin.prod_univ_one, one_mul] using h
  rw [hlin, LinearMap.det_baseChange, hdet, map_pow, map_neg, map_one]

/-- The determinant sign of the inverse normalizer after scalar extension. -/
theorem determinant_algebraRestrictionAut_tensorFactorAut_inv_pow
    (b : Basis (Fin d) K L) (bB : Basis (Fin d) B (B ⊗[K] L)) {σ : L ≃ₐ[K] L}
    (hσ : IsCyclicAlgebra σ d) (m k : ℕ) :
    GeneralLinear.determinant (algebraRestrictionAut bB m (tensorFactorAut B σ ^ k))⁻¹ =
      inductionSign (F := B) m d ^ k := by
  let τ := tensorFactorAut B σ
  have hpow (i : ℕ) : (τ ^ i).toLinearMap = τ.toLinearMap ^ i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ' τ, pow_succ' τ.toLinearMap, ← ih]
      rfl
  have hdet : GeneralLinear.determinant (algebraRestrictionAut bB m (τ ^ k)) =
      inductionSign (F := B) m d ^ k := by
    apply Units.ext
    rw [determinant_algebraRestrictionAut, hpow, map_pow, det_tensorFactorAut B b hσ]
    simp only [inductionSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_mul]
    congr 1
    ac_rfl
  rw [map_inv, hdet]
  have hsign : (-1 : Bˣ)⁻¹ = -1 := Units.ext (by simp)
  rw [inductionSign, ← inv_pow, ← inv_pow, hsign]

end Tensor

/-- After scalar extension of a cyclic field extension, the transfer factor
transforms by the determinant character of the inverse normalizer. -/
def CyclicInductionAlgebraFactorCovarianceStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (L : Type v) [Field L] [Algebra K L]
    (B : Type w) [Field B] [Algebra K B] (σ : L ≃ₐ[K] L) (d : ℕ), IsCyclicAlgebra σ d →
    ∀ (_b : Basis (Fin d) K L) (bB : Basis (Fin d) B (B ⊗[K] L)) (m : ℕ)
      (aB : B → ℝ) (κ : Bˣ →* Circle) (e₀ : B ⊗[K] L)
      (γ : GeneralLinear m (B ⊗[K] L)) (k : ℕ),
      let τ := tensorFactorAut B σ
      let x := (algebraRestrictionAut bB m (τ ^ k))⁻¹
      let Δ := algebraInductionTransferFactor aB bB κ τ e₀
      Δ (entrywiseAut (τ ^ k) m γ) =
        (κ (GeneralLinear.determinant x) : ℂ) * Δ γ

theorem cyclicInductionAlgebraFactorCovariance :
    CyclicInductionAlgebraFactorCovarianceStatement.{u, v, w} := by
  intro K _ _ L _ _ B _ _ σ d hσ b bB m aB κ e₀ γ k τ x Δ
  let : Algebra.FormallyEtale K L := hσ.formallyEtale
  have hτ : IsCyclicAlgebra τ d := hσ.scalarExtension B
  change algebraInductionTransferFactor aB bB κ τ e₀ (entrywiseAut (τ ^ k) m γ) = _
  rw [algebraInductionTransferFactor_entrywiseAut_pow aB bB κ hτ,
    determinant_algebraRestrictionAut_tensorFactorAut_inv_pow B b bB hσ]

end Langlands.BaseChange
