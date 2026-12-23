import Langlands.Endoscopy.Data.OutComplexLie
import Langlands.Representation.RealReductive.LieAlgebra
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration

/-! # The complex Lie algebra of a polynomially defined subgroup of `GL_n(ℂ)` -/

open Matrix NormedSpace Langlands.LinearLieGroup
open Langlands.Group.AlgebraicMatrixPowers Langlands.GroupScheme.GeneralLinear
open scoped Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option autoImplicit false

namespace Langlands.Group.MatrixGroupLieAlgebra

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

theorem continuous_values (k : Coordinate (Fin n)) :
    Continuous fun g : GL (Fin n) ℂ => values g k := by
  cases k with
  | entry i j =>
    exact Units.continuous_val.matrix_elem i j
  | inverseEntry i j =>
    exact Units.continuous_coe_inv.matrix_elem i j

/-- A polynomially defined subgroup of `GL_n(ℂ)` is closed. -/
theorem isClosed_of_isPolynomiallyDefined {H : Subgroup (GL (Fin n) ℂ)}
    (hH : IsPolynomiallyDefined H) : IsClosed (H : Set (GL (Fin n) ℂ)) := by
  obtain ⟨S, hS⟩ := hH
  have he : (H : Set (GL (Fin n) ℂ)) =
      ⋂ p ∈ S, {g : GL (Fin n) ℂ | MvPolynomial.eval (values g) p = 0} := by
    ext g
    simp only [SetLike.mem_coe, hS g, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
  exact (MvPolynomial.continuous_eval p).comp (continuous_pi fun k => continuous_values k)

/-- The commutator polynomial `(X s - s X)_{ij}` in the entry coordinates. -/
noncomputable def commutatorPolynomial (s : Mat) (i j : Fin n) :
    MvPolynomial (Coordinate (Fin n)) ℂ :=
  ∑ k, (MvPolynomial.X (Coordinate.entry i k) * MvPolynomial.C (s k j) -
    MvPolynomial.C (s i k) * MvPolynomial.X (Coordinate.entry k j))

theorem eval_commutatorPolynomial (g : GL (Fin n) ℂ) (s : Mat) (i j : Fin n) :
    MvPolynomial.eval (values g) (commutatorPolynomial s i j) =
      ((g : Mat) * s - s * (g : Mat)) i j := by
  simp [commutatorPolynomial, values, Matrix.mul_apply, Finset.sum_sub_distrib]

/-- The intersection of a polynomially defined subgroup with a centralizer is polynomially
defined. -/
theorem isPolynomiallyDefined_inf_centralizer {H : Subgroup (GL (Fin n) ℂ)}
    (hH : IsPolynomiallyDefined H) (T : Set (GL (Fin n) ℂ)) :
    IsPolynomiallyDefined (H ⊓ Subgroup.centralizer T) := by
  obtain ⟨S, hS⟩ := hH
  refine ⟨S ∪ {q | ∃ s ∈ T, ∃ i j, q = commutatorPolynomial (s : Mat) i j}, fun g => ?_⟩
  rw [Subgroup.mem_inf, hS g, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨h1, h2⟩ p (hp | ⟨s, hs, i, j, rfl⟩)
    · exact h1 p hp
    · have hsg : (g : Mat) * (s : Mat) = (s : Mat) * (g : Mat) := by
        have := congrArg Units.val (h2 s hs)
        rw [Units.val_mul, Units.val_mul] at this
        exact this.symm
      rw [eval_commutatorPolynomial, hsg, sub_self, Matrix.zero_apply]
  · intro h
    refine ⟨fun p hp => h p (Or.inl hp), fun s hs => Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul]
    ext i j
    have := h _ (Or.inr ⟨s, hs, i, j, rfl⟩)
    rw [eval_commutatorPolynomial, Matrix.sub_apply, sub_eq_zero] at this
    exact this.symm

/-- A finite-dimensional, hence closed, subspace of matrices contains the sum of every summable
family of its elements. -/
theorem mem_of_hasSum (P : Submodule ℂ Mat) {f : ℕ → Mat} {a : Mat} (hf : HasSum f a)
    (h : ∀ k, f k ∈ P) : a ∈ P :=
  P.closed_of_finiteDimensional.mem_of_tendsto hf.tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ => P.sum_mem fun k _ => h k)

/-- If every power of `X` lies in a subspace `P` of matrices, so does `exp X`. -/
theorem exp_mem_of_pow_mem (P : Submodule ℂ Mat) {X : Mat} (h : ∀ k : ℕ, X ^ k ∈ P) :
    exp X ∈ P :=
  mem_of_hasSum P (exp_series_hasSum_exp' (𝕂 := ℂ) X) fun k => P.smul_mem _ (h k)

/-- If every positive power of `X` lies in a subspace `P` of matrices, so does `exp X - 1`. -/
theorem exp_sub_one_mem_of_pow_mem (P : Submodule ℂ Mat) {X : Mat}
    (h : ∀ k : ℕ, X ^ (k + 1) ∈ P) : exp X - 1 ∈ P := by
  have hs := (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := ℂ) X)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul] at hs
  exact mem_of_hasSum P hs fun k => P.smul_mem _ (h k)

variable (H : Subgroup (GL (Fin n) ℂ)) (hH : IsPolynomiallyDefined H)

/-- The complex Lie algebra of a polynomially defined subgroup `H` of `GL_n(ℂ)`: the matrices
`X` with `exp (t X) ∈ H` for every real `t`. -/
noncomputable def lieAlgebra : LieSubalgebra ℂ Mat where
  carrier := lieSubmodule H (isClosed_of_isPolynomiallyDefined hH)
  add_mem' := (lieSubmodule H _).add_mem
  zero_mem' := (lieSubmodule H _).zero_mem
  smul_mem' c X hX := by
    have he : c • X = c.re • X + c.im • (Complex.I • X) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring
    rw [he]
    exact (lieSubmodule H _).add_mem ((lieSubmodule H _).smul_mem _ hX)
      ((lieSubmodule H _).smul_mem _
        (Langlands.Endoscopy.Data.smul_I_mem_lieSubmodule H hH _ X hX))
  lie_mem' {X Y} hX hY := by
    rw [Ring.lie_def]
    exact Langlands.RealReductive.mul_sub_mul_mem_lieSubmodule _ hX hY

variable {H hH}

theorem mem_lieAlgebra {X : Mat} :
    X ∈ lieAlgebra H hH ↔ X ∈ lieSubmodule H (isClosed_of_isPolynomiallyDefined hH) :=
  Iff.rfl

theorem mem_lieAlgebra_iff {X : Mat} :
    X ∈ lieAlgebra H hH ↔ ∀ t : ℝ, expUnit Mat (t • X) ∈ H :=
  mem_lieSubmodule (isClosed_of_isPolynomiallyDefined hH)

theorem expUnit_mem {X : Mat} (hX : X ∈ lieAlgebra H hH) : expUnit Mat X ∈ H :=
  expUnit_mem_of_mem_lieSubmodule (isClosed_of_isPolynomiallyDefined hH) hX

theorem expUnit_complex_smul_mem {X : Mat} (hX : X ∈ lieAlgebra H hH) (z : ℂ) :
    expUnit Mat (z • X) ∈ H :=
  Langlands.Endoscopy.Data.expUnit_complex_smul_mem H hH
    (isClosed_of_isPolynomiallyDefined hH) X hX z

theorem lieAlgebra_mono {K : Subgroup (GL (Fin n) ℂ)} (hK : IsPolynomiallyDefined K)
    (hHK : H ≤ K) : lieAlgebra H hH ≤ lieAlgebra K hK := fun _ hX =>
  mem_lieAlgebra_iff.mpr fun t => hHK (mem_lieAlgebra_iff.mp hX t)

/-- Conjugation by an element normalizing `H` preserves the Lie algebra of `H`. -/
theorem conj_mem_lieAlgebra {g : GL (Fin n) ℂ} (hg : ∀ y ∈ H, g * y * g⁻¹ ∈ H) {X : Mat}
    (hX : X ∈ lieAlgebra H hH) : (g : Mat) * X * ((g⁻¹ : GL (Fin n) ℂ) : Mat) ∈
      lieAlgebra H hH := by
  rw [mem_lieAlgebra_iff]
  intro t
  have he : t • ((g : Mat) * X * ((g⁻¹ : GL (Fin n) ℂ) : Mat)) =
      (g : Mat) * (t • X) * ((g⁻¹ : GL (Fin n) ℂ) : Mat) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [he, expUnit_conj]
  exact hg _ (mem_lieAlgebra_iff.mp hX t)

/-- A subgroup of `GL_n(ℂ)` containing the exponentials of the Lie algebra of a connected
polynomially defined subgroup `H` contains `H`. -/
theorem le_of_forall_expUnit_mem (hconn : IsConnected (H : Set (GL (Fin n) ℂ)))
    {K : Subgroup (GL (Fin n) ℂ)} (hK : ∀ X ∈ lieAlgebra H hH, expUnit Mat X ∈ K) : H ≤ K := by
  intro k hk
  have hc := isClosed_of_isPolynomiallyDefined hH
  have h := isExpLieAlgebra_of_isClosed H hc
  have : ConnectedSpace H := isConnected_iff_connectedSpace.mp hconn
  have hk' : (⟨k, hk⟩ : H) ∈ Subgroup.closure (Set.range h.expG) := by
    rw [h.closure_range_expG]
    show (⟨k, hk⟩ : H) ∈ connectedComponent (1 : H)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have hle : Subgroup.closure (Set.range h.expG) ≤ K.comap H.subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    exact hK X X.2
  exact hle hk'

/-- In a connected polynomially defined subgroup, an element of `GL_n(ℂ)` commuting with the
exponentials of the Lie algebra commutes with the whole subgroup. -/
theorem commute_of_forall_commute_expUnit (hconn : IsConnected (H : Set (GL (Fin n) ℂ)))
    {B : GL (Fin n) ℂ} (hB : ∀ X ∈ lieAlgebra H hH, Commute (expUnit Mat X) B)
    {k : GL (Fin n) ℂ} (hk : k ∈ H) : Commute k B := by
  have := le_of_forall_expUnit_mem hconn (K := Subgroup.centralizer {B})
    (fun X hX => Subgroup.mem_centralizer_singleton_iff.mpr (hB X hX).eq) hk
  exact (Subgroup.mem_centralizer_singleton_iff.mp this)

/-- An invertible matrix commuting with every element of `H` commutes with its Lie algebra. -/
theorem commute_of_commute_subgroup {B : Mat} (hB : ∀ k ∈ H, Commute B (k : Mat)) {X : Mat}
    (hX : X ∈ lieAlgebra H hH) : Commute B X :=
  commute_of_forall_commute_exp fun t => by
    simpa only [coe_expUnit] using hB _ (mem_lieAlgebra_iff.mp hX t)

end Langlands.Group.MatrixGroupLieAlgebra
