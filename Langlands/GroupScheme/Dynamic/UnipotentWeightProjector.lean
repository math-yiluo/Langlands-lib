import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterWeights
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.MatrixRepresentation

/-! # Weight blocks of points of a dynamic unipotent subgroup -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinear

variable {n : Type} [Fintype n] [DecidableEq n] {R : CommRingCat.{u}}
  (χ : (Gm (Spec R)).toGrp ⟶ groupScheme n R)

/-- Conjugating a cocharacter of `GL_n` by a base point conjugates its weight projectors. -/
theorem weightProjector_innerIso (g : GL n R) (a : ℤ) :
    weightProjector (χ ≫ (innerIso (groupScheme n R) (baseOfMatrix R g)).hom) a =
      (g : Matrix n n R) * weightProjector χ a * ((g⁻¹ : GL n R) : Matrix n n R) := by
  ext i j
  rw [weightProjector_apply, weightMatrix_innerIso, ← map_inv]
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.map_apply, Matrix.mul_apply,
    weightProjector_apply]
  have key : ∀ (r s : R) (p : LaurentPolynomial R),
      algebraMap R (LaurentPolynomial R) r * p * algebraMap R (LaurentPolynomial R) s =
        (r * s) • p := by
    intro r s p
    rw [Algebra.smul_def, map_mul]
    ring
  simp only [Finset.sum_mul, key, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The weight projectors of a diagonal cocharacter are the diagonal indicator matrices of the
indices of the given weight. -/
theorem weightProjector_diagonalCocharacter (e : n → ℤ) (a : ℤ) :
    weightProjector (diagonalCocharacter n R e) a =
      Matrix.diagonal fun i => if e i = a then (1 : R) else 0 := by
  ext i j
  rw [weightProjector_apply, weightMatrix_diagonalCocharacter, coe_diagonalUnits]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, cocharacterLaurentUnit_zpow,
      LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
    rfl

/-- A matrix that is the identity on the weight blocks `e i ≤ e j` is unchanged on each
diagonal weight block. -/
theorem diagonal_indicator_mul_mul_of_blockUnipotent {A : Type*} [CommRing A] (e : n → ℤ)
    (a : ℤ) {Y : Matrix n n A} (hY : ∀ i j, e i ≤ e j → Y i j = (1 : Matrix n n A) i j) :
    (Matrix.diagonal fun i => if e i = a then (1 : A) else 0) * Y *
        (Matrix.diagonal fun i => if e i = a then (1 : A) else 0) =
      Matrix.diagonal fun i => if e i = a then (1 : A) else 0 := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : e i = a
  · by_cases hj : e j = a
    · rw [ite_eq_left hi, ite_eq_left hj, one_mul, mul_one, hY i j (hi.trans hj.symm).le]
      by_cases hij : i = j
      · subst hij
        simp [hi]
      · rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    · rw [ite_eq_right hj, mul_zero]
      by_cases hij : i = j
      · subst hij
        exact absurd hi hj
      · rw [Matrix.diagonal_apply_ne _ hij]
  · rw [ite_eq_right hi, zero_mul, zero_mul]
    by_cases hij : i = j
    · subst hij
      simp [hi]
    · rw [Matrix.diagonal_apply_ne _ hij]

/-- On an affine test, membership in the block unipotent subgroup functor makes the actual
coefficient matrix the identity on the weight blocks `e i ≤ e j`. -/
theorem affinePointsEquiv_apply_of_mem_blockUnipotent (e : n → ℤ) (S : CommAlgCat.{u} R)
    {x : (algSpec R).obj (op S) ⟶ (groupScheme n R).X}
    (hx : x ∈ (blockUnipotent n R e).carrier ((algSpec R).obj (op S))) {i j : n}
    (hij : e i ≤ e j) :
    (affinePointsEquiv n R S x : Matrix n n S) i j = (1 : Matrix n n S) i j := by
  have h := (mem_blockUnipotent e).1 hx i j hij
  rw [pointsEquiv_eq_affinePointsEquiv, coe_map_GL, Matrix.map_apply] at h
  apply (ConcreteCategory.bijective_of_isIso (Corepresented.affineSectionsIso S).inv).1
  refine h.trans ?_
  by_cases hij' : i = j
  · subst hij'
    simp
  · simp [Matrix.one_apply_ne hij']

section Field

variable {K : Type u} [Field K]
  (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ groupScheme n (CommRingCat.of K))

/-- The weight projectors of a cocharacter of `GL_n` over a field, conjugated into diagonal
indicator matrices. -/
theorem exists_weightProjector_eq_conj_diagonal :
    ∃ (g : GL n K) (e : n → ℤ), ∀ a : ℤ,
      weightProjector ψ a = ((g⁻¹ : GL n K) : Matrix n n K) *
        (Matrix.diagonal fun i => if e i = a then (1 : K) else 0) * (g : Matrix n n K) ∧
      ∀ {A : Type u} [CommRing A] [Algebra K A]
        (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)) ⟶
          (groupScheme n (CommRingCat.of K)).X),
        x ∈ (Dynamic.unipotent ψ).carrier
            ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A))) →
        ∀ i j, e i ≤ e j →
          (((Matrix.GeneralLinearGroup.map (algebraMap K A) g *
              affinePointsEquiv n (CommRingCat.of K) (CommAlgCat.of (CommRingCat.of K) A) x *
              (Matrix.GeneralLinearGroup.map (algebraMap K A) g)⁻¹ : GL n A) :
            Matrix n n A) i j = (1 : Matrix n n A) i j) := by
  obtain ⟨g, e, hge⟩ := exists_matrix_innerIso_comp_eq_diagonalCocharacter ψ
  refine ⟨g, e, fun a => ⟨?_, ?_⟩⟩
  · have h := weightProjector_innerIso ψ g a
    rw [hge, weightProjector_diagonalCocharacter] at h
    rw [h]
    simp only [← Matrix.mul_assoc]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  · intro A _ _ x hx i j hij
    have hx' := (Dynamic.mem_unipotent_conj ψ (baseOfMatrix (CommRingCat.of K) g)).1 hx
    rw [hge, unipotent_diagonalCocharacter] at hx'
    have h := affinePointsEquiv_apply_of_mem_blockUnipotent e _ hx' hij
    rw [map_mul, map_mul, map_inv, affinePointsEquiv_constantPoint_baseOfMatrix] at h
    exact h

/-- A point of the dynamic unipotent subgroup of a cocharacter of `GL_n` acts as the identity on
each weight block: `E_a x E_a = E_a` for every weight projector `E_a`. -/
theorem weightProjector_mul_mul_weightProjector_of_mem_unipotent
    {A : Type u} [CommRing A] [Algebra K A]
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)) ⟶
      (groupScheme n (CommRingCat.of K)).X)
    (hx : x ∈ (Dynamic.unipotent ψ).carrier
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)))) (a : ℤ) :
    (weightProjector ψ a).map (algebraMap K A) *
        (affinePointsEquiv n (CommRingCat.of K) (CommAlgCat.of (CommRingCat.of K) A) x :
          Matrix n n A) * (weightProjector ψ a).map (algebraMap K A) =
      (weightProjector ψ a).map (algebraMap K A) := by
  obtain ⟨g, e, h⟩ := exists_weightProjector_eq_conj_diagonal ψ
  obtain ⟨hπ, hU⟩ := h a
  have hY := hU x hx
  set G' := Matrix.GeneralLinearGroup.map (algebraMap K A) g
  set X := affinePointsEquiv n (CommRingCat.of K) (CommAlgCat.of (CommRingCat.of K) A) x
  have hD : (Matrix.diagonal fun i => if e i = a then (1 : K) else 0).map (algebraMap K A) =
      Matrix.diagonal fun i => if e i = a then (1 : A) else 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : e i = a <;> simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hg : (g : Matrix n n K).map (algebraMap K A) = (G' : Matrix n n A) :=
    (coe_map_GL _ _).symm
  have hginv : ((g⁻¹ : GL n K) : Matrix n n K).map (algebraMap K A) =
      ((G'⁻¹ : GL n A) : Matrix n n A) := by
    rw [← map_inv]
    exact (coe_map_GL _ _).symm
  have hkey := diagonal_indicator_mul_mul_of_blockUnipotent e a hY
  rw [Units.val_mul, Units.val_mul] at hkey
  rw [hπ, Matrix.map_mul, Matrix.map_mul, hD, hg, hginv]
  calc ((G'⁻¹ : GL n A) : Matrix n n A) * (Matrix.diagonal fun i => if e i = a then (1 : A) else 0) *
          (G' : Matrix n n A) * (X : Matrix n n A) *
          (((G'⁻¹ : GL n A) : Matrix n n A) *
            (Matrix.diagonal fun i => if e i = a then (1 : A) else 0) * (G' : Matrix n n A)) =
        ((G'⁻¹ : GL n A) : Matrix n n A) *
          ((Matrix.diagonal fun i => if e i = a then (1 : A) else 0) *
            ((G' : Matrix n n A) * (X : Matrix n n A) * ((G'⁻¹ : GL n A) : Matrix n n A)) *
            (Matrix.diagonal fun i => if e i = a then (1 : A) else 0)) *
          (G' : Matrix n n A) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hkey]

end Field

end Langlands.GroupScheme.GeneralLinear

namespace Langlands.GroupScheme.MatrixRepresentation

open _root_.Langlands.GroupScheme.GeneralLinear

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  {n : Type} [Fintype n] [DecidableEq n]

/-- In a matrix representation `ρ`, a point of the dynamic unipotent subgroup `U(ν)` acts as the
identity on each weight block of `ν`: `E_a ρ(x) E_a = E_a` for the weight projectors `E_a` of
`ρ ∘ ν`. -/
theorem weightProjector_mul_affineMatrix_mul_of_mem_unipotent (ρ : MatrixRepresentation G n)
    (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) {A : Type u} [CommRing A] [Algebra K A]
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)) ⟶ G.X)
    (hx : x ∈ (Dynamic.unipotent ν).carrier
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)))) (a : ℤ) :
    (weightProjector (ν ≫ ρ) a).map (algebraMap K A) *
        (ρ.affineMatrix (CommAlgCat.of (CommRingCat.of K) A) x : Matrix n n A) *
        (weightProjector (ν ≫ ρ) a).map (algebraMap K A) =
      (weightProjector (ν ≫ ρ) a).map (algebraMap K A) := by
  rw [affineMatrix_apply]
  exact weightProjector_mul_mul_weightProjector_of_mem_unipotent (ν ≫ ρ) (x ≫ ρ.hom.hom)
    (Dynamic.unipotent_le_comap ν ρ _ hx) a

end Langlands.GroupScheme.MatrixRepresentation
