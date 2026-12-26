import Langlands.Endoscopy.GeometricTransfer.KCharacterBlock

/-! # Bounded inversion inside a redundant family of real matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open Langlands.GroupScheme SimultaneousTransfer KFrame KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {K : MW.KSpace} {C : Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E) {J : Type} (δ : J → Z.RegularRow R) (q : Column K)

/-- Pointwise character separation on common representatives including the desired source.
No enumeration or cohomology model is fixed across different source points. -/
def HasShifts : Prop := ∃ (p : K.points) (m : RegularModel (K.θ p.1) p.2)
    (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (I : Type) (a : I → Column K) (i : I)
    (B : Z.OrbitRows R p m hθ a δ), a i = q ∧ B.Separates

/-- A bound independent of the number of columns or choice of square submatrix. -/
def inverseBound (root : J → ℂˣ) (j : J) : ℝ :=
  ‖(columnIndex C q : ℂ) * (root j : ℂ)⁻¹ * (Z.rowFactor R (δ j) q)⁻¹‖

private theorem norm_div_card (n : ℕ) (hn : 0 < n) (x y z : ℂ) :
    ‖x * (n : ℂ)⁻¹ * y * z‖ ≤ ‖x * y * z‖ := by
  rw [show x * (n : ℂ)⁻¹ * y * z = (n : ℂ)⁻¹ * (x * y * z) by ac_rfl,
    norm_mul, norm_inv, Complex.norm_natCast]
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)

/-- The weights recover the orbital coordinate for every transfer satisfying the rows. -/
def Recovers [Fintype J] (w : J → ℂ) : Prop :=
  ∀ L : ∀ e, KOrbital.I C →ₗ[ℂ] (Z.upper e).SI,
    (∀ e, (Z.rows R e).IsTransfer (L e)) → ∀ x,
    (KOrbital.invariant C).tests.eval q x = ∑ j, w j *
      (Z.upper (δ j).1).orbital.tests.eval (δ j).2.val (L (δ j).1 x)

variable {Z R δ q} [Fintype J] {root : J → ℂˣ}

/-- Extend a pointwise inverse by zero on all unused indices. -/
theorem HasShifts.boundedInverse (h : Z.HasShifts R δ q)
    (hr : ∀ j r, Z.inRow R (δ j) r → (root j : ℂ) = Z.rowRoot R (δ j) r) :
    ∃ w : J → ℂ, (∀ j, ‖w j‖ ≤ Z.inverseBound R δ q root j) ∧ Z.Recovers R δ q w := by
  obtain ⟨p, m, hθ, I, a, i, B, rfl, hB⟩ := h
  have := finite_classSubgroup m hθ
  have : Finite I := Finite.of_injective B.coord B.coord.injective
  let := Fintype.ofFinite I
  obtain ⟨s, M, _, hM⟩ := hB.block root fun j k => hr j (a k) ((B.reps j _).mpr ⟨k, rfl⟩)
  let w (j : J) : ℂ := if j ∈ Set.range s then
      (columnIndex C (a i) : ℂ) * (Fintype.card I : ℂ)⁻¹ * (root j : ℂ)⁻¹ *
        (Z.rowFactor R (δ j) (a i))⁻¹ else 0
  refine ⟨w, fun j => ?_, fun L ht x => ?_⟩
  · by_cases hj : j ∈ Set.range s
    · rw [show w j = _ from ite_eq_left hj]
      exact norm_div_card (Fintype.card I) (Fintype.card_pos_iff.mpr ⟨i⟩) _ _ _
    · rw [show w j = 0 from ite_eq_right hj, norm_zero]
      exact norm_nonneg _
  · let f (k : I) := (KOrbital.invariant C).tests.eval (a k) x
    refine (congrFun (M.left f).symm i).trans ?_
    refine Fintype.sum_of_injective s s.injective _ _ ?_ ?_
    · intro j hj
      rw [show w j = 0 from ite_eq_right hj, zero_mul]
    · intro k
      have he : (Z.upper (δ (s k)).1).orbital.tests.eval (δ (s k)).2.val (L (δ (s k)).1 x) =
          M.forward f k := (Z.enumerates R (hM k)).eval (ht _) x
      have hm := (B.reps (s k) (a i)).mpr ⟨i, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := (hM k).2.2 i
      rw [he, FiniteBlock.inverseCoeff, h₁, h₂, h₃, ← hr (s k) (a i) hm]
      exact congrArg (fun u => u * M.forward f k)
        (ite_eq_left (show s k ∈ Set.range s from ⟨k, rfl⟩)).symm

end Langlands.Endoscopy.GeometricTransfer.KDiagram
