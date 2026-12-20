import Langlands.GroupScheme.Unipotent.UnitriangularNaturality
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Unitriangular equations from matrix coefficients of a bialgebra

Let `C` be a commutative bialgebra over a field `F` with an `n × n` matrix `M` of elements
satisfying `Δ M_{ij} = ∑ₗ M_{il} ⊗ M_{lj}` and `ε M_{ij} = δ_{ij}`, generating `C` as an
algebra, with `M_{ii} = 1` and `M_{ij} = 0` for `j < i`. The kernel of the evaluation
`F[x_{ij}] → C, x_{ij} ↦ M_{ij}` is a family of unitriangular equations whose solutions in an
`F`-algebra `R` are exactly the matrices `(χ M_{ij})` for algebra maps `χ : C → R`; products
of solutions correspond to convolution of algebra maps. A bialgebra endomorphism `σ` of `C`
induces a polynomial endomorphism of the solution monoids, acting on solutions by
`(χ M_{ij}) ↦ (χ (σ M_{ij}))`.
-/

noncomputable section

universe u

namespace Langlands.GroupScheme.Unipotent

open Finset TensorProduct

variable (F : Type u) [Field F] (C : Type u) [CommRing C] [Bialgebra F C] (n : ℕ)

/-- An `n × n` matrix of coefficients of a bialgebra: multiplicative for the
comultiplication, the identity matrix under the counit, generating, and upper
unitriangular. -/
structure UnitriangularCoefficients where
  /-- The coefficient matrix. -/
  M : Matrix (Fin n) (Fin n) C
  comul_apply : ∀ i j, Coalgebra.comul (R := F) (M i j) = ∑ l, M i l ⊗ₜ[F] M l j
  counit_apply : ∀ i j, Coalgebra.counit (R := F) (M i j) = if i = j then 1 else 0
  adjoin_eq_top : Algebra.adjoin F (Set.range fun p : Fin n × Fin n => M p.1 p.2) = ⊤
  diag : ∀ i, M i i = 1
  lower : ∀ i j, j < i → M i j = 0

namespace UnitriangularCoefficients

variable {F C n} (K : UnitriangularCoefficients F C n)

theorem matEval_surjective : Function.Surjective (matEval F n K.M) := by
  intro c
  have h : c ∈ (⊤ : Subalgebra F C) := Algebra.mem_top
  rw [← K.adjoin_eq_top, Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf⟩

theorem matEval_map_M {R : Type*} [CommRing R] [Algebra F R] (χ : C →ₐ[F] R)
    (f : MvPolynomial (Fin n × Fin n) F) :
    matEval F n (K.M.map χ) f = χ (matEval F n K.M f) :=
  matEval_map χ K.M f

/-- A matrix killed by every relation among the coefficients is the image of the coefficient
matrix under an algebra map. -/
theorem exists_algHom {R : Type*} [CommRing R] [Algebra F R] {g : Matrix (Fin n) (Fin n) R}
    (hg : ∀ f ∈ RingHom.ker (matEval F n K.M), matEval F n g f = 0) :
    ∃ χ : C →ₐ[F] R, K.M.map χ = g := by
  let e := Ideal.quotientKerAlgEquivOfSurjective K.matEval_surjective
  let q : (MvPolynomial (Fin n × Fin n) F ⧸ RingHom.ker (matEval F n K.M)) →ₐ[F] R :=
    Ideal.Quotient.liftₐ (RingHom.ker (matEval F n K.M)) (matEval F n g) hg
  let χ : C →ₐ[F] R := q.comp (e.symm : C →ₐ[F] _)
  refine ⟨χ, ?_⟩
  ext i j
  have h1 : K.M i j = matEval F n K.M (MvPolynomial.X (i, j)) := by
    simp [matEval, MvPolynomial.aeval_X]
  have h2 : e.symm (matEval F n K.M (MvPolynomial.X (i, j))) =
      Ideal.Quotient.mk _ (MvPolynomial.X (i, j)) := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  rw [Matrix.map_apply, h1]
  change q (e.symm _) = _
  rw [h2]
  simp only [q, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp [matEval]

/-- Convolution of algebra maps through the comultiplication. -/
def conv {R : Type*} [CommRing R] [Algebra F R] (χ ψ : C →ₐ[F] R) : C →ₐ[F] R :=
  (Algebra.TensorProduct.productMap χ ψ).comp (Bialgebra.comulAlgHom F C)

theorem map_conv {R : Type*} [CommRing R] [Algebra F R] (χ ψ : C →ₐ[F] R) :
    K.M.map (conv χ ψ) = K.M.map χ * K.M.map ψ := by
  ext i j
  simp only [Matrix.map_apply, conv, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    K.comul_apply, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Matrix.mul_apply]

theorem map_counit {R : Type*} [CommRing R] [Algebra F R] :
    K.M.map ((Algebra.ofId F R).comp (Bialgebra.counitAlgHom F C)) = 1 := by
  ext i j
  simp only [Matrix.map_apply, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, K.counit_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- The unitriangular equations: all polynomial relations among the coefficients. -/
def equations : UnitriangularEquations F n where
  ideal := RingHom.ker (matEval F n K.M)
  diag_mem i := by
    rw [RingHom.mem_ker, map_sub, map_one]
    simp [matEval, MvPolynomial.aeval_X, K.diag]
  lower_mem i j h := by
    rw [RingHom.mem_ker]
    simp [matEval, MvPolynomial.aeval_X, K.lower i j h]
  one_mem' f hf := by
    have h := K.map_counit (R := F)
    have h' : (Algebra.ofId F F).comp (Bialgebra.counitAlgHom F C) =
        Bialgebra.counitAlgHom F C := AlgHom.ext fun _ => rfl
    rw [h'] at h
    rw [← h, K.matEval_map_M, RingHom.mem_ker.1 hf, map_zero]
  mul_mem' R _ _ g h hg hh := by
    obtain ⟨χ, rfl⟩ := K.exists_algHom hg
    obtain ⟨ψ, rfl⟩ := K.exists_algHom hh
    intro f hf
    rw [← K.map_conv, K.matEval_map_M, RingHom.mem_ker.1 hf, map_zero]

theorem mem_points_iff {R : Type*} [CommRing R] [Algebra F R]
    {g : Matrix (Fin n) (Fin n) R} : g ∈ K.equations.points R ↔ ∃ χ : C →ₐ[F] R, K.M.map χ = g := by
  constructor
  · exact fun hg => K.exists_algHom hg
  · rintro ⟨χ, rfl⟩ f hf
    rw [K.matEval_map_M, RingHom.mem_ker.1 hf, map_zero]

theorem map_mem_points {R : Type*} [CommRing R] [Algebra F R] (χ : C →ₐ[F] R) :
    K.M.map χ ∈ K.equations.points R :=
  K.mem_points_iff.2 ⟨χ, rfl⟩

/-- Polynomials expressing the images of the coefficients under an algebra endomorphism. -/
def endoPoly (σ : C →ₐ[F] C) (p : Fin n × Fin n) : MvPolynomial (Fin n × Fin n) F :=
  (K.matEval_surjective (σ (K.M p.1 p.2))).choose

theorem matEval_endoPoly (σ : C →ₐ[F] C) (p : Fin n × Fin n) :
    matEval F n K.M (K.endoPoly σ p) = σ (K.M p.1 p.2) :=
  (K.matEval_surjective (σ (K.M p.1 p.2))).choose_spec

theorem polyMap_endoPoly {R : Type*} [CommRing R] [Algebra F R] (σ : C →ₐ[F] C)
    (χ : C →ₐ[F] R) : polyMap (K.endoPoly σ) (K.M.map χ) = K.M.map (χ.comp σ) := by
  ext i j
  rw [polyMap, K.matEval_map_M, K.matEval_endoPoly]
  rfl

/-- A bialgebra endomorphism induces a polynomial endomorphism of the solution monoids. -/
def polyEndo (σ : C →ₐc[F] C) : K.equations.PolyEndo where
  P := K.endoPoly (σ : C →ₐ[F] C)
  mem_points' R _ _ g hg := by
    obtain ⟨χ, rfl⟩ := K.mem_points_iff.1 hg
    rw [K.polyMap_endoPoly]
    exact K.map_mem_points _
  map_mul' R _ _ g h hg hh := by
    obtain ⟨χ, rfl⟩ := K.mem_points_iff.1 hg
    obtain ⟨ψ, rfl⟩ := K.mem_points_iff.1 hh
    rw [← K.map_conv, K.polyMap_endoPoly, K.polyMap_endoPoly, K.polyMap_endoPoly, ← K.map_conv]
    ext i j
    simp only [Matrix.map_apply, conv, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    rw [show (σ : C →ₐ[F] C) (K.M i j) = σ (K.M i j) from rfl,
      ← CoalgHomClass.map_comp_comul_apply σ, K.comul_apply, map_sum, map_sum, map_sum]
    simp only [TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul]
    rfl

theorem polyMap_polyEndo {R : Type*} [CommRing R] [Algebra F R] (σ : C →ₐc[F] C)
    (χ : C →ₐ[F] R) : polyMap (K.polyEndo σ).P (K.M.map χ) = K.M.map (χ.comp (σ : C →ₐ[F] C)) :=
  K.polyMap_endoPoly _ χ

end UnitriangularCoefficients

end Langlands.GroupScheme.Unipotent
