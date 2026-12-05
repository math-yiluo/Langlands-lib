import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.CyclicInductionAlgebraFactorCovariance
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.LeviClassSystem
import Langlands.Global.AdelicFunctoriality.NormReduction

/-! # The restriction embedding over a split algebra -/

noncomputable section

open scoped BigOperators

namespace Langlands.BaseChange

open Module Langlands.JacquetLanglands
open Langlands.GeneralLinear (BlockShape)

universe u v

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E] {m d : ℕ}

/-- The standard Levi with one block of upper rank `m` for each split factor. -/
abbrev cyclicInductionSplitBlockShape (m d : ℕ) (hm : 0 < m) : BlockShape (m * d) where
  length := d
  size := fun _ => m
  positive := fun _ => hm
  sum_eq := by simp [Nat.mul_comm]

variable (hm : 0 < m) (e : E ≃ₐ[F] (Fin d → F))

local notation "B" => cyclicInductionSplitBlockShape m d hm

/-- Entrywise evaluation in the split algebra identifies the upper group with
the product of the standard Levi blocks. -/
def cyclicInductionSplitLeviEquiv : GeneralLinear m E ≃* (B).Levi F :=
  (Units.mapEquiv (e.toRingEquiv.mapMatrix.trans Matrix.piRingEquiv).toMulEquiv).trans
    MulEquiv.piUnits

private theorem splitLeviEquiv_entry (γ : GeneralLinear m E) (i : Fin d) (a b : Fin m) :
    cyclicInductionSplitLeviEquiv hm e γ i a b = e (γ a b) i := rfl

private def splitAlgebraBasis : Basis (Fin d) F E :=
  (Pi.basisFun F (Fin d)).map e.symm.toLinearEquiv

private theorem leftMulMatrix_splitAlgebraBasis (x : E) (i j : Fin d) :
    Algebra.leftMulMatrix (splitAlgebraBasis e) x i j =
      if i = j then e x i else 0 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [splitAlgebraBasis, Basis.map_repr, Pi.basisFun_apply, Pi.single_apply, mul_ite]

private def splitLeviReindex : Fin (m * d) ≃ Fin (m * d) :=
  finProdFinEquiv.symm.trans <| (Equiv.prodComm (Fin m) (Fin d)).trans <|
    (Equiv.sigmaEquivProd (Fin d) (Fin m)).symm.trans (B).indexEquiv

private theorem splitLeviReindex_symm_index (i : Fin d) (a : Fin m) :
    (splitLeviReindex hm (d := d)).symm ((B).index i a) = finProdFinEquiv (a, i) := by
  apply (splitLeviReindex hm (d := d)).injective
  simp [splitLeviReindex, BlockShape.index, Equiv.sigmaEquivProd]
  rfl

private theorem algebraRestrictionEmbedding_entry (b : Basis (Fin d) F E)
    (γ : GeneralLinear m E) (p q : Fin m × Fin d) :
    algebraRestrictionEmbedding b m γ (finProdFinEquiv p) (finProdFinEquiv q) =
      Algebra.leftMulMatrix b (γ p.1 q.1) p.2 q.2 := by
  let r := finProdFinEquiv.symm (finProdFinEquiv p)
  let s := finProdFinEquiv.symm (finProdFinEquiv q)
  change Algebra.leftMulMatrix b (γ r.1 s.1) r.2 s.2 = _
  simp only [r, s, Equiv.symm_apply_apply]

private theorem reindex_splitAlgebraBasis (γ : GeneralLinear m E) :
    GeneralLinear.reindex (R := F) (splitLeviReindex hm (d := d))
      (algebraRestrictionEmbedding (splitAlgebraBasis e) m γ) =
      (B).leviEmbedding F (cyclicInductionSplitLeviEquiv hm e γ) := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := (B).indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (B).indexEquiv.surjective y
  change algebraRestrictionEmbedding (splitAlgebraBasis e) m γ
    ((splitLeviReindex hm (d := d)).symm ((B).index i a))
    ((splitLeviReindex hm (d := d)).symm ((B).index j b)) =
    (B).leviEmbedding F (cyclicInductionSplitLeviEquiv hm e γ) ((B).index i a) ((B).index j b)
  rw [splitLeviReindex_symm_index, splitLeviReindex_symm_index, algebraRestrictionEmbedding_entry,
    leftMulMatrix_splitAlgebraBasis]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, BlockShape.leviEmbedding_apply_same, splitLeviEquiv_entry]
  · rw [ite_eq_right hij, BlockShape.leviEmbedding_apply_ne _ _ _ _ _ hij]

set_option maxHeartbeats 1500000 in
/-- One lower conjugator identifies the restriction embedding in any basis
with the standard block diagonal embedding. It works for every upper point. -/
theorem exists_conj_algebraRestrictionEmbedding_splitLevi (b : Basis (Fin d) F E) :
    ∃ x : GeneralLinear (m * d) F, ∀ γ : GeneralLinear m E,
      algebraRestrictionEmbedding b m γ =
        x * (B).leviEmbedding F (cyclicInductionSplitLeviEquiv hm e γ) * x⁻¹ := by
  let c := algebraRestrictionColumnBasis b m
  let c₀ := algebraRestrictionColumnBasis (splitAlgebraBasis e) m
  let p := splitLeviReindex hm (d := d)
  let c' := c₀.reindex p
  let x : GeneralLinear (m * d) F :=
    ⟨c.toMatrix c', c'.toMatrix c, Basis.toMatrix_mul_toMatrix_flip _ _,
      Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨x, fun γ => ?_⟩
  let A := (Matrix.toLinAlgEquiv' γ.val).restrictScalars F
  have h₀ : LinearMap.toMatrix c₀ c₀ A = (algebraRestrictionEmbedding (splitAlgebraBasis e) m γ).val :=
    (AuxiliaryTransfer.toMatrixAlgEquiv_eq_toMatrix c₀ A).symm.trans
      (algebraRestrictionMatrixAlgHom_eq_toMatrix (splitAlgebraBasis e) γ.val).symm
  have hReindex : LinearMap.toMatrix c' c' A = Matrix.reindex p p (LinearMap.toMatrix c₀ c₀ A) := by
    ext i j
    simp only [c', LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
  have h : LinearMap.toMatrix c' c' A =
      ((B).leviEmbedding F (cyclicInductionSplitLeviEquiv hm e γ)).val := by
    rw [hReindex, h₀]
    exact congrArg Units.val (reindex_splitAlgebraBasis hm e γ)
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← h]
  change algebraRestrictionMatrixAlgHom b m γ.val =
    c.toMatrix c' * LinearMap.toMatrix c' c' A * c'.toMatrix c
  rw [algebraRestrictionMatrixAlgHom_eq_toMatrix, AuxiliaryTransfer.toMatrixAlgEquiv_eq_toMatrix]
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _).symm

private theorem norm_weylDiscriminantRing_splitLevi (γ : GeneralLinear m E) :
    Algebra.norm F (AuxiliaryTransfer.weylDiscriminantRing γ) =
      ∏ i : Fin d, weylDiscriminant (cyclicInductionSplitLeviEquiv hm e γ i) := by
  rw [← Algebra.norm_eq_of_algEquiv e,
    Langlands.Global.AdelicFunctoriality.norm_pi F (Fin d) (fun _ => F)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Algebra.norm_self, MonoidHom.id_apply, AuxiliaryTransfer.weylDiscriminant_eq_ring]
  exact AuxiliaryTransfer.map_weylDiscriminantRing
    ((Pi.evalRingHom (fun _ : Fin d => F) i).comp e.toRingHom) γ

/-- At a regular split element the positive discriminant ratio is the square
root of the absolute relative parabolic discriminant. -/
theorem algebraInductionDiscriminantRatio_splitLevi
    (aF : F →* ℝ) (ha : ∀ t : F, 0 ≤ aF t) (b : Basis (Fin d) F E)
    (γ : GeneralLinear m E) (hγ : IsRegularSemisimple (algebraRestrictionEmbedding b m γ)) :
    algebraInductionDiscriminantRatio aF b γ =
      Real.sqrt (aF (relativeParabolicDiscriminant (B) F (cyclicInductionSplitLeviEquiv hm e γ))) := by
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_splitLevi hm e b
  let l := cyclicInductionSplitLeviEquiv hm e γ
  have hl : IsRegularSemisimple ((B).leviEmbedding F l) := by
    have hconj : x⁻¹ * algebraRestrictionEmbedding b m γ * x = (B).leviEmbedding F l := by
      rw [hx]
      change x⁻¹ * (x * (B).leviEmbedding F l * x⁻¹) * x = _
      group
    exact hconj ▸ isRegularSemisimple_conj hγ x
  have hi (i : Fin d) : IsRegularSemisimple (l i) := isRegularSemisimple_block (B) hl i
  have hD (i : Fin d) : weylDiscriminant (l i) ≠ 0 := by
    obtain ⟨hu, heq⟩ := det_ordinaryWeylDifferential _ (hi i)
    exact heq ▸ hu.ne_zero
  have hn : Algebra.norm F (AuxiliaryTransfer.weylDiscriminantRing γ) ≠ 0 := by
    rw [norm_weylDiscriminantRing_splitLevi hm e]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  have hnt : Real.sqrt (aF (Algebra.norm F (AuxiliaryTransfer.weylDiscriminantRing γ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (ha _) ((isUnit_iff_ne_zero.mpr hn).map aF).ne_zero.symm)).ne'
  have hfactor :
      weylDiscriminant (algebraRestrictionEmbedding b m γ) =
        Algebra.norm F (AuxiliaryTransfer.weylDiscriminantRing γ) *
          relativeParabolicDiscriminant (B) F l := by
    rw [hx, weylDiscriminant_conj, weylDiscriminant_leviEmbedding _ _ hi,
      norm_weylDiscriminantRing_splitLevi hm e]
  rw [algebraInductionDiscriminantRatio, hfactor, map_mul, Real.sqrt_mul (ha _)]
  exact (div_eq_iff hnt).mpr (mul_comm _ _)

/-- The split restriction embedding and its discriminant ratio in
standard Levi coordinates. -/
def CyclicInductionSplitLeviStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [CommRing E] [Algebra F E]
    (m d : ℕ) (hm : 0 < m) (e : E ≃ₐ[F] (Fin d → F)) (b : Basis (Fin d) F E),
    let shape := cyclicInductionSplitBlockShape m d hm
    let components := cyclicInductionSplitLeviEquiv hm e
    (∃ x : GeneralLinear (m * d) F, ∀ γ : GeneralLinear m E,
      algebraRestrictionEmbedding b m γ = x * shape.leviEmbedding F (components γ) * x⁻¹) ∧
    (∀ (aF : F →* ℝ), (∀ t : F, 0 ≤ aF t) → ∀ γ : GeneralLinear m E,
      IsRegularSemisimple (algebraRestrictionEmbedding b m γ) →
      algebraInductionDiscriminantRatio aF b γ =
        Real.sqrt (aF (relativeParabolicDiscriminant shape F (components γ))))

theorem cyclicInductionSplitLevi : CyclicInductionSplitLeviStatement.{u, v} := by
  intro F _ E _ _ m d hm e b
  refine ⟨exists_conj_algebraRestrictionEmbedding_splitLevi hm e b, ?_⟩
  intro aF ha γ hγ
  exact algebraInductionDiscriminantRatio_splitLevi hm e aF ha b γ hγ

end Langlands.BaseChange
