import Langlands.BaseChange.OrdinaryWeylOrbit
import Langlands.JacquetLanglands.DivisionDeterminantWindow
import Langlands.JacquetLanglands.DivisionWeylHaarLocal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Matching rational Weyl tori and their determinant windows -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.CentralSimple Langlands.QuotientIntegration
open Set

universe u

/-- A pair of rational tori exhibited as the centralizers of corresponding elements. -/
structure MatchedWeylTori (F D : Type u) [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] (n : ℕ) where
  splitPoint : GeneralLinear n F
  divisionPoint : Dˣ
  correspondence : Corresponds F D splitPoint divisionPoint

namespace MatchedWeylTori

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ}

/-- The split elliptic torus in the pair. -/
def splitTorus (P : MatchedWeylTori F D n) : WeylTorus F n :=
  ⟨glCentralizer P.splitPoint, P.splitPoint, P.correspondence.1.1, rfl⟩

/-- The division torus in the pair. -/
def divisionTorus (P : MatchedWeylTori F D n) : DivisionWeylTorus F D :=
  ⟨divisionCentralizer P.divisionPoint, P.divisionPoint, P.correspondence.2.1, rfl⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [TopologicalSpace D] [IsModuleTopology F D]

/-- The group isomorphism on the torus points. -/
def centralizerEquiv (P : MatchedWeylTori F D n) : P.splitTorus.val ≃ₜ* P.divisionTorus.val :=
  P.correspondence.centralizerEquiv

/-- The homeomorphism on their regular subspaces. -/
def regularHomeomorph (P : MatchedWeylTori F D n) :
    P.splitTorus.regularPoints ≃ₜ P.divisionTorus.regularPoints :=
  P.correspondence.regularCentralizerHomeomorph

/-- Regular points correspond under the torus homeomorphism. -/
theorem corresponds_regularHomeomorph (P : MatchedWeylTori F D n) (t : P.splitTorus.regularPoints) :
    Corresponds F D t.val.val (P.regularHomeomorph t).val.val :=
  (P.correspondence.on_centralizerEquiv t.val).mp t.property

/-- The determinant order on the division torus is the reduced degree times the split order. -/
theorem divisionNormOrder_eq (P : MatchedWeylTori F D n) (t : P.splitTorus.val) :
    divisionNormOrder F D (P.centralizerEquiv t).val = determinantOrder F n t.val ^ n := by
  classical
  let b := Module.finBasis F D
  have hrank : Module.finrank F D = n ^ 2 := by
    rw [P.correspondence.eq_reducedDegree, pow_two]
    exact (reducedNorm_degree_spec F D).2
  have hchar : (Algebra.leftMulMatrix b (P.centralizerEquiv t).val.val).charpoly = t.val.val.charpoly ^ n := by
    rw [charpoly_leftMulMatrix_eq_reducedCharpoly_pow, ← P.correspondence.eq_reducedDegree]
    exact congrArg (fun p : Polynomial F => p ^ n)
      (P.correspondence.centralizerEquiv_charpoly_eq t).symm
  have hn : Algebra.norm F (P.centralizerEquiv t).val.val = t.val.val.det ^ n := by
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff, hchar,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Fintype.card_fin, hrank]
    conv_rhs => rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
      Polynomial.coeff_zero_eq_eval_zero, mul_pow, ← pow_mul, ← pow_two]
  have hu : Units.map (Algebra.norm F : D →* F) (P.centralizerEquiv t).val =
      GeneralLinear.determinant t.val ^ n := Units.ext hn
  simp only [divisionNormOrder, determinantOrder, MonoidHom.comp_apply, hu, map_pow]

/-- The split determinant window maps onto the division determinant window on a matched pair. -/
theorem mem_divisionDeterminantWindow_iff (P : MatchedWeylTori F D n) (t : P.splitTorus.val) :
    (P.centralizerEquiv t).val ∈ divisionDeterminantWindow F D ↔
      t.val ∈ degreeWindow (determinantOrder F n) n 0 := by
  have hn : (0 : ℤ) < n := by
    exact_mod_cast P.correspondence.eq_reducedDegree ▸ reducedDegree_pos F D
  have hd : Module.finrank F D = n ^ 2 := by
    rw [P.correspondence.eq_reducedDegree, pow_two]
    exact (reducedNorm_degree_spec F D).2
  change (0 ≤ (divisionNormOrder F D (P.centralizerEquiv t).val).toAdd ∧
      _ < 0 + (Module.finrank F D : ℤ)) ↔ (0 ≤ (determinantOrder F n t.val).toAdd ∧
      _ < 0 + (n : ℤ))
  rw [P.divisionNormOrder_eq t, toAdd_pow, nsmul_eq_mul, hd, Nat.cast_pow, pow_two, zero_add, zero_add]
  exact and_congr (mul_nonneg_iff_of_pos_left hn) (mul_lt_mul_iff_right₀ hn)

/-- At corresponding elements, membership in the split and division Weyl images agrees. -/
theorem mem_range_orbitMap_iff (P : MatchedWeylTori F D n)
    {g : GeneralLinear n F} {g' : Dˣ} (h : Corresponds F D g g') :
    g ∈ range P.splitTorus.ordinaryOrbitMap ↔ g' ∈ range P.divisionTorus.orbitMap := by
  constructor
  · rintro ⟨⟨q, t⟩, hq⟩
    obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap P.splitTorus.val x = q := Quotient.exists_rep q
    rw [P.splitTorus.ordinaryOrbitMap_mk] at hq
    have hpoly : t.val.val.val.charpoly = g.val.charpoly := by rw [← hq, charpoly_conj]
    let t' := P.regularHomeomorph t
    have ht := P.corresponds_regularHomeomorph t
    have he := ht.2.2.symm.trans (hpoly.trans h.2.2)
    obtain ⟨y, hy⟩ := exists_divisionConj_of_regular_coefficients_eq F D t'.property
      ((divisionCoefficients_eq_iff F D).mpr he)
    exact ⟨(leftQuotientMap P.divisionTorus.val y, t'),
      (P.divisionTorus.orbitMap_mk y t').trans hy⟩
  · rintro ⟨⟨q, t'⟩, hq⟩
    obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap P.divisionTorus.val x = q := Quotient.exists_rep q
    rw [P.divisionTorus.orbitMap_mk] at hq
    have hpoly : reducedCharpoly F D t'.val.val.val = reducedCharpoly F D g'.val := by
      rw [← hq, reducedCharpoly_unit_conj]
    let t := P.regularHomeomorph.symm t'
    have ht := P.corresponds_regularHomeomorph t
    have he : P.regularHomeomorph t = t' := P.regularHomeomorph.apply_symm_apply t'
    rw [he] at ht
    obtain ⟨y, hy⟩ := matrixConj_of_squarefree_charpoly_eq t.val.val.val g.val t.property.squarefree
      (ht.2.2.trans (hpoly.trans h.2.2.symm))
    refine ⟨(leftQuotientMap P.splitTorus.val y⁻¹, t), ?_⟩
    rw [P.splitTorus.ordinaryOrbitMap_mk, inv_inv]
    exact Units.ext hy

end MatchedWeylTori

end Langlands.JacquetLanglands
