import Langlands.Endoscopy.Weighted.CommutingToral
import Langlands.Endoscopy.Weighted.UniformNullstellensatz

/-! # Equations for a normalized commuting pair -/

noncomputable section
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.CommutingPerturbation

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 9000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {d n : ℕ}
  (c : FiniteCoordinates G d) (ρ : MatrixRepresentation G (Fin n))
  (x : Additive (lieKernel G F))
  {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

local notation "coord[" R "]" => c.equiv (CommAlgCat.of (CommRingCat.of F) R)

theorem coordinates_map (f : A →ₐ[F] B) (y : Additive (lieKernel G A)) (i : Fin d) :
    f (coord[A] y i) = coord[B] (lieKernelMapLinear G f y) i :=
  (congrFun (c.naturality (CommAlgCat.ofHom f) y) i).symm

theorem tangent_charpoly_coeff_map (f : A →ₐ[F] B) (y : Additive (lieKernel G A)) (i : ℕ) :
    f ((ρ.kernelDifferential A y).charpoly.coeff i) =
      (ρ.kernelDifferential B (lieKernelMapLinear G f y)).charpoly.coeff i := by
  change _ = (ρ.tangentMatrix B (lieKernelMap G f y.toMul)).charpoly.coeff i
  rw [MatrixRepresentation.tangentMatrix_naturality]
  change _ = ((ρ.kernelDifferential A y).map f.toRingHom).charpoly.coeff i
  rw [Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

/-- The normalization, bracket and characteristic coefficient equations.
The last two inputs are independent perturbations of the two invariants. -/
def pairEquations (y z v w : Additive (lieKernel G A)) : Option (Fin d ⊕ ℕ ⊕ ℕ) → A
  | none => ∏ i, (1 - coord[A] z i)
  | some (.inl i) => coord[A] ⁅y,z⁆ i
  | some (.inr (.inl i)) => ((adjointRepresentation c).kernelDifferential A y).charpoly.coeff i -
      ((adjointRepresentation c).kernelDifferential A
        (lieKernelMapLinear G (Algebra.ofId F A) x + v)).charpoly.coeff i
  | some (.inr (.inr i)) => (ρ.kernelDifferential A z).charpoly.coeff i -
      (ρ.kernelDifferential A w).charpoly.coeff i

theorem pairEquations_map (f : A →ₐ[F] B) (y z v w : Additive (lieKernel G A))
    (j : Option (Fin d ⊕ ℕ ⊕ ℕ)) :
    f (pairEquations c ρ x y z v w j) =
    pairEquations c ρ x (lieKernelMapLinear G f y) (lieKernelMapLinear G f z)
      (lieKernelMapLinear G f v) (lieKernelMapLinear G f w) j := by
  rcases j with _ | (i | i | i)
  · simp only [pairEquations, map_prod, map_sub, map_one]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun b : B => 1 - b) (coordinates_map c f z i)
  · have e := coordinates_map c f ⁅y,z⁆ i
    rw [lieKernelMapLinear_lie] at e
    exact e
  · simp only [pairEquations, map_sub, tangent_charpoly_coeff_map]
    rw [map_add (lieKernelMapLinear G f), lieKernelMapLinear_base]
  · simp only [pairEquations, map_sub, tangent_charpoly_coeff_map]

theorem pairEquations_zero_iff {K : Type u} [Field K] [Algebra F K]
    (y z v w : Additive (lieKernel G K)) :
    (∀ j, pairEquations c ρ x y z v w j = 0) ↔
      (∃ i, coord[K] z i = 1) ∧ ⁅y,z⁆ = 0 ∧
      ((adjointRepresentation c).kernelDifferential K y).charpoly =
        ((adjointRepresentation c).kernelDifferential K
          (lieKernelMapLinear G (Algebra.ofId F K) x + v)).charpoly ∧
      (ρ.kernelDifferential K z).charpoly = (ρ.kernelDifferential K w).charpoly := by
  constructor
  · intro h
    refine ⟨?_, ?_, Polynomial.ext fun i => sub_eq_zero.mp (h (some (.inr (.inl i)))),
      Polynomial.ext fun i => sub_eq_zero.mp (h (some (.inr (.inr i))))⟩
    · simpa only [pairEquations, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
        sub_eq_zero, eq_comm (a := (1 : K))] using h none
    · apply (coord[K]).injective
      rw [map_zero]
      exact funext fun i => h (some (.inl i))
  · rintro ⟨⟨i, hi⟩, h, h₁, h₂⟩ (_ | (j | j | j))
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    · unfold pairEquations
      rw [h]
      exact congrFun (coord[K]).map_zero j
    · simp only [pairEquations, h₁, sub_self]
    · simp only [pairEquations, h₂, sub_self]

open MvPolynomial

local notation "R" => MvPolynomial (Fin 4 × Fin d) F

/-- One of four generic vectors, in the given coordinates. -/
def blockVector (t : Fin 4 × Fin d → A) (j : Fin 4) : Additive (lieKernel G A) :=
  (coord[A]).symm (fun i => t (j, i))

theorem blockVector_coord (t : Fin 4 × Fin d → A) (j : Fin 4) (i : Fin d) :
    coord[A] (blockVector c t j) i = t (j, i) :=
  congrFun ((coord[A]).apply_symm_apply _) i

theorem blockVector_eval (t : Fin 4 × Fin d → A) (j : Fin 4) :
    lieKernelMapLinear G (aeval t : R →ₐ[F] A) (blockVector c X j) = blockVector c t j := by
  apply (coord[A]).injective
  funext i
  exact (coordinates_map c (aeval t : R →ₐ[F] A) (blockVector c X j) i).symm.trans (by
    rw [blockVector_coord, blockVector_coord, aeval_X])

/-- The polynomials in four blocks of variables for the normalized pair
and its two perturbations. -/
def pairPolynomials : Option (Fin d ⊕ ℕ ⊕ ℕ) → R :=
  pairEquations c ρ x (blockVector c X 0) (blockVector c X 1)
    (blockVector c X 2) (blockVector c X 3)

theorem pairPolynomials_eval (t : Fin 4 × Fin d → A) (j : Option (Fin d ⊕ ℕ ⊕ ℕ)) :
    aeval t (pairPolynomials c ρ x j) =
      pairEquations c ρ x (blockVector c t 0) (blockVector c t 1)
        (blockVector c t 2) (blockVector c t 3) j := by
  unfold pairPolynomials
  rw [pairEquations_map, blockVector_eval, blockVector_eval, blockVector_eval, blockVector_eval]

end Langlands.Endoscopy.Weighted.CommutingPerturbation
