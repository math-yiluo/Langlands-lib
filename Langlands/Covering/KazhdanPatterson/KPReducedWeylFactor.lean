import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.BaseChange.WeylDiscriminantRegularity
import Langlands.Galois.QuadraticFrobeniusPatching.Polynomial

/-! # The reduced Weyl factor, including repeated eigenvalues -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson

open BaseChange _root_.Polynomial
open scoped Classical
open private adjointCharpoly_of_upperTriangular triangularDiagonalUnit from
  Langlands.BaseChange.WeylDiscriminantRegularity
open private exists_upperTriangular_conjugate from
  Langlands.Galois.QuadraticFrobeniusPatching.Polynomial

variable {F E : Type} [Field F] [Field E] {n : ℕ}

/-- The characteristic polynomial at the shifted adjoint action. -/
def kpAdjointPolynomial (g : GeneralLinear n F) : F[X] :=
  (linearAdjoint g - LinearMap.id).charpoly

/-- The first nonzero coefficient of the shifted adjoint characteristic polynomial. -/
def kpReducedDiscriminant (g : GeneralLinear n F) : F := (kpAdjointPolynomial g).trailingCoeff

theorem kpReducedDiscriminant_ne_zero (g : GeneralLinear n F) : kpReducedDiscriminant g ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.mpr (LinearMap.charpoly_monic _).ne_zero

theorem kpAdjointPolynomial_conj (u γ : GeneralLinear n F) :
    kpAdjointPolynomial (u * γ * u⁻¹) = kpAdjointPolynomial γ := by
  let e : Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
    LinearEquiv.ofLinearMap (linearAdjoint u) (linearAdjoint u⁻¹)
      (LinearMap.ext fun X => by simp [linearAdjoint, mul_assoc])
      (LinearMap.ext fun X => by simp [linearAdjoint, mul_assoc])
  have hconj : e.conj (linearAdjoint γ - LinearMap.id) =
      linearAdjoint (u * γ * u⁻¹) - LinearMap.id := by
    apply LinearMap.ext
    intro X
    simp [e, LinearEquiv.conj_apply, linearAdjoint, mul_assoc, mul_sub, sub_mul]
  rw [kpAdjointPolynomial, kpAdjointPolynomial, ← hconj, LinearEquiv.charpoly_conj]

theorem kpAdjointPolynomial_map (φ : F →+* E) (γ : GeneralLinear n F) :
    (kpAdjointPolynomial γ).map φ = kpAdjointPolynomial (Matrix.GeneralLinearGroup.map φ γ) := by
  have hF := LinearMap.charpoly_toMatrix (linearAdjoint γ - LinearMap.id)
    (Matrix.stdBasis F (Fin n) (Fin n))
  have hE := LinearMap.charpoly_toMatrix
    (linearAdjoint (Matrix.GeneralLinearGroup.map φ γ) - LinearMap.id)
    (Matrix.stdBasis E (Fin n) (Fin n))
  have hmat : LinearMap.toMatrix (Matrix.stdBasis E (Fin n) (Fin n))
      (Matrix.stdBasis E (Fin n) (Fin n))
        (linearAdjoint (Matrix.GeneralLinearGroup.map φ γ) - LinearMap.id) =
      (LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n))
        (Matrix.stdBasis F (Fin n) (Fin n)) (linearAdjoint γ - LinearMap.id)).map φ := by
    ext p q
    rw [Matrix.map_apply, toMatrix_linearAdjoint_sub_one_apply,
      toMatrix_linearAdjoint_sub_one_apply, ← Matrix.GeneralLinearGroup.map_inv,
      Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply, map_sub,
      map_mul]
    split_ifs <;> simp
  rw [kpAdjointPolynomial, kpAdjointPolynomial, ← hF, ← hE, hmat, Matrix.charpoly_map]

theorem kpReducedDiscriminant_map (φ : F →+* E) (γ : GeneralLinear n F) :
    φ (kpReducedDiscriminant γ) = kpReducedDiscriminant (Matrix.GeneralLinearGroup.map φ γ) := by
  unfold kpReducedDiscriminant
  rw [← kpAdjointPolynomial_map, trailingCoeff, trailingCoeff, coeff_map]
  simp only [natTrailingDegree, trailingDegree, support_map_of_injective _ φ.injective]

theorem exists_upper_conj [IsAlgClosed E] (g : GeneralLinear n E) :
    ∃ h : GeneralLinear n E, (h⁻¹ * g * h).val.IsUpperTriangular := by
  obtain ⟨P, Q, hPQ, ht⟩ := exists_upperTriangular_conjugate n g.val
  exact ⟨⟨P, Q, hPQ, mul_eq_one_comm.mp hPQ⟩, ht⟩

theorem kpAdjointPolynomial_triangular (g : GeneralLinear n F) (hg : g.val.IsUpperTriangular) :
    kpAdjointPolynomial g = ∏ p : Fin n × Fin n,
      (X - C (g.val p.1 p.1 / g.val p.2 p.2 - 1)) := by
  rw [kpAdjointPolynomial, adjointCharpoly_of_upperTriangular g hg]
  refine Finset.prod_congr rfl fun p _ => ?_
  let u := triangularDiagonalUnit g hg p.2
  have he : (g⁻¹).val p.2 p.2 = (g.val p.2 p.2)⁻¹ := Units.val_inv_eq_inv_val u
  rw [he, div_eq_mul_inv]

private def trailingHom : F[X] →* F where
  toFun := trailingCoeff
  map_one' := by simp [trailingCoeff]
  map_mul' := trailingCoeff_mul

/-- Each eigenvalue pair contributes its usual factor, with zero factors omitted. -/
theorem kpReducedDiscriminant_triangular (g : GeneralLinear n F) (hg : g.val.IsUpperTriangular) :
    kpReducedDiscriminant g = ∏ p : Fin n × Fin n,
      (if g.val p.1 p.1 = g.val p.2 p.2 then 1 else 1 - g.val p.1 p.1 / g.val p.2 p.2) := by
  change trailingHom (kpAdjointPolynomial g) = _
  rw [kpAdjointPolynomial_triangular g hg, map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hz : g.val p.2 p.2 ≠ 0 := (triangularDiagonalUnit g hg p.2).ne_zero
  change trailingCoeff (X - C (g.val p.1 p.1 / g.val p.2 p.2 - 1)) = _
  split
  · rename_i he
    simp [he, div_self hz, trailingCoeff, natTrailingDegree_X]
  · rename_i he
    rw [trailingCoeff_eq_coeff_zero]
    · simp
    · simpa using (sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq hz).mp he)))

private theorem trailing_of_regular_upper (g : GeneralLinear n F) (hg : g.val.IsUpperTriangular)
    (h : weylDiscriminant g ≠ 0) : kpReducedDiscriminant g = weylDiscriminant g := by
  let d := fun p : Fin n × Fin n => X - C (g.val p.1 p.1 / g.val p.2 p.2 - 1)
  let U := Finset.univ (α := Fin n)
  have hd : ∏ p ∈ U.diag, d p = X ^ n := by
    rw [Finset.prod_congr rfl (g := fun _ => X)]
    · rw [Finset.prod_const, Finset.diag_card, Finset.card_univ, Fintype.card_fin]
    · intro p hp
      rw [Finset.mem_diag] at hp
      have hz : g.val p.2 p.2 ≠ 0 := (triangularDiagonalUnit g hg p.2).ne_zero
      simp [d, hp.2, div_self hz]
  let P := ∏ p ∈ U.offDiag, d p
  have he : kpAdjointPolynomial g = P * X ^ n := by
    rw [kpAdjointPolynomial_triangular g hg, ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag, Finset.prod_union (Finset.disjoint_diag_offDiag _),
      ← hd, mul_comm]
  have hc : weylDiscriminant g = P.coeff 0 := by
    change (kpAdjointPolynomial g).coeff n = _
    rw [he, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self]
  rw [hc] at h ⊢
  rw [kpReducedDiscriminant, he, trailingCoeff_mul, trailingCoeff_eq_coeff_zero h]
  simp [trailingCoeff, natTrailingDegree_X_pow]

theorem kpReducedDiscriminant_eq_of_ne_zero (g : GeneralLinear n F) (h : weylDiscriminant g ≠ 0) :
    kpReducedDiscriminant g = weylDiscriminant g := by
  let φ := algebraMap F (AlgebraicClosure F)
  obtain ⟨u, hu⟩ := exists_upper_conj (Matrix.GeneralLinearGroup.map φ g)
  apply φ.injective
  have hφ : φ (weylDiscriminant g) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr h
  rw [kpReducedDiscriminant_map, map_weylDiscriminant]
  have hc := kpAdjointPolynomial_conj u⁻¹ (Matrix.GeneralLinearGroup.map φ g)
  rw [inv_inv] at hc
  have hw := weylDiscriminant_conj u⁻¹ (Matrix.GeneralLinearGroup.map φ g)
  rw [inv_inv] at hw
  rw [← hw, kpReducedDiscriminant, ← hc]
  exact trailing_of_regular_upper _ hu (by rw [hw, ← map_weylDiscriminant]; exact hφ)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

def kpReducedWeylFactor (g : GeneralLinear n F) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (kpReducedDiscriminant g))

theorem kpReducedWeylFactor_pos (g : GeneralLinear n F) : 0 < kpReducedWeylFactor g :=
  Real.sqrt_pos.mpr (AbsoluteValue.pos _ (kpReducedDiscriminant_ne_zero g))

theorem kpReducedWeylFactor_regular {g : GeneralLinear n F} (hg : JacquetLanglands.IsRegularSemisimple g) :
    kpReducedWeylFactor g = kpWeylDiscriminantFactor g := by
  have hd := det_ordinaryWeylDifferential g hg
  have h : weylDiscriminant g ≠ 0 := hd.2 ▸ hd.1.ne_zero
  rw [kpReducedWeylFactor, kpReducedDiscriminant_eq_of_ne_zero _ h]
  rfl

end Langlands.KazhdanPatterson
