import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Exchange of two-factor blocks up to closure

In a group with separately continuous multiplication, inclusions of the form `X ⊆ closure Y`
are stable under multiplication by fixed sets on either side and compose. Four constituent
exchanges up to closure then combine into exchange of two-factor blocks up to closure, by the
set calculation of `twoFactorBlockExchange`.
-/

noncomputable section

open scoped Pointwise

namespace Langlands.Geometry.Building

section ClosureCalculus

variable {M : Type*} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- `A · closure S ⊆ closure (A · S)`, by continuity of each left translation. -/
theorem set_mul_closure_subset (A S : Set M) : A * closure S ⊆ closure (A * S) := by
  rintro _ ⟨a, ha, x, hx, rfl⟩
  exact map_mem_closure (f := fun y => a * y) (continuous_const_mul a) hx
    fun s hs => Set.mul_mem_mul ha hs

/-- `closure S · A ⊆ closure (S · A)`, by continuity of each right translation. -/
theorem closure_mul_set_subset (S A : Set M) : closure S * A ⊆ closure (S * A) := by
  rintro _ ⟨x, hx, a, ha, rfl⟩
  exact map_mem_closure (f := fun y => y * a) (continuous_mul_const a) hx
    fun s hs => Set.mul_mem_mul hs ha

omit [Group M] [SeparatelyContinuousMul M] in
/-- Inclusions in closures compose. -/
theorem subset_closure_trans {X Y W : Set M} (h₁ : X ⊆ closure Y) (h₂ : Y ⊆ closure W) :
    X ⊆ closure W :=
  h₁.trans (closure_minimal h₂ isClosed_closure)

/-- Left multiplication by a fixed set preserves an inclusion in a closure. -/
theorem left_mul_subset_closure {X Y : Set M} (h : X ⊆ closure Y) (L : Set M) :
    L * X ⊆ closure (L * Y) :=
  (Set.mul_subset_mul_left h).trans (set_mul_closure_subset L Y)

/-- Right multiplication by a fixed set preserves an inclusion in a closure. -/
theorem right_mul_subset_closure {X Y : Set M} (h : X ⊆ closure Y) (R : Set M) :
    X * R ⊆ closure (Y * R) :=
  (Set.mul_subset_mul_right h).trans (closure_mul_set_subset Y R)

/-- Multiplication by fixed sets on both sides preserves an inclusion in a closure. -/
theorem mul_subset_closure_mul {X Y : Set M} (h : X ⊆ closure Y) (L R : Set M) :
    L * X * R ⊆ closure (L * Y * R) :=
  right_mul_subset_closure (left_mul_subset_closure h L) R

end ClosureCalculus

variable {M : Type*} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- **Two-factor block exchange up to closure.** Let `P = A B` and `Q = C D` be products of
subgroups, both normalized by `Z`. If the four constituent exchanges hold up to closure, then
`P Q ⊆ closure (Q Z P)`. This is `twoFactorBlockExchange` with every exact inclusion of a
constituent exchange replaced by an inclusion in a closure. -/
theorem twoFactorBlockExchange_closure
    (A B C D P Q Z : Subgroup M)
    (hP : (P : Set M) = (A : Set M) * B)
    (hQ : (Q : Set M) = (C : Set M) * D)
    (hA : A ≤ P) (hB : B ≤ P) (hC : C ≤ Q)
    (hZP : Z ≤ Subgroup.normalizer (P : Set M))
    (hZQ : Z ≤ Subgroup.normalizer (Q : Set M))
    (hAC : (A : Set M) * C ⊆ closure ((C : Set M) * Z * A))
    (hBC : (B : Set M) * C ⊆ closure ((C : Set M) * Z * P))
    (hAD : (A : Set M) * D ⊆ closure ((Q : Set M) * Z * A))
    (hBD : (B : Set M) * D ⊆ closure ((D : Set M) * Z * B)) :
    (P : Set M) * Q ⊆ closure ((Q : Set M) * Z * P) := by
  have hPZ : (P : Set M) * Z = (Z : Set M) * P :=
    (Subgroup.set_mul_normalizer_comm (Z : Set M) P hZP).symm
  have hQZ : (Q : Set M) * Z = (Z : Set M) * Q :=
    (Subgroup.set_mul_normalizer_comm (Z : Set M) Q hZQ).symm
  have absorbP (R : Set M) : R * Z * P * Z * P = R * Z * P := by
    calc
      R * Z * P * Z * P = R * Z * ((P : Set M) * Z) * P := by
        simp only [mul_assoc]
      _ = R * Z * ((Z : Set M) * P) * P := by rw [hPZ]
      _ = R * ((Z : Set M) * Z) * ((P : Set M) * P) := by
        simp only [mul_assoc]
      _ = R * Z * P := by rw [coe_mul_coe, coe_mul_coe]
  have hPD : (P : Set M) * D ⊆ closure ((Q : Set M) * Z * P) := by
    have t₁ : (P : Set M) * D = (A : Set M) * ((B : Set M) * D) := by
      rw [hP, mul_assoc]
    have t₂ : (A : Set M) * ((B : Set M) * D) ⊆
        closure ((A : Set M) * ((D : Set M) * Z * B)) :=
      left_mul_subset_closure hBD _
    have t₃ : (A : Set M) * ((D : Set M) * Z * B) =
        ((A : Set M) * D) * ((Z : Set M) * B) := by
      simp only [mul_assoc]
    have t₄ : ((A : Set M) * D) * ((Z : Set M) * B) ⊆
        closure (((Q : Set M) * Z * A) * ((Z : Set M) * B)) :=
      right_mul_subset_closure hAD _
    have t₅ : ((Q : Set M) * Z * A) * ((Z : Set M) * B) ⊆ (Q : Set M) * Z * P := by
      calc
        ((Q : Set M) * Z * A) * ((Z : Set M) * B) ⊆
            ((Q : Set M) * Z * P) * ((Z : Set M) * P) :=
          Set.mul_subset_mul (Set.mul_subset_mul_left hA) (Set.mul_subset_mul_left hB)
        _ = (Q : Set M) * Z * P * Z * P := by simp only [mul_assoc]
        _ = (Q : Set M) * Z * P := absorbP _
    rw [t₁]
    refine subset_closure_trans t₂ ?_
    rw [t₃]
    exact t₄.trans (closure_mono t₅)
  have e₁ : (P : Set M) * Q = (A : Set M) * ((B : Set M) * C) * D := by
    rw [hP, hQ]
    simp only [mul_assoc]
  have s₁ : (A : Set M) * ((B : Set M) * C) * D ⊆
      closure ((A : Set M) * ((C : Set M) * Z * P) * D) :=
    mul_subset_closure_mul hBC _ _
  have e₂ : (A : Set M) * ((C : Set M) * Z * P) * D =
      ((A : Set M) * C) * ((Z : Set M) * P * D) := by
    simp only [mul_assoc]
  have s₂ : ((A : Set M) * C) * ((Z : Set M) * P * D) ⊆
      closure (((C : Set M) * Z * A) * ((Z : Set M) * P * D)) :=
    right_mul_subset_closure hAC _
  have s₃ : ((C : Set M) * Z * A) * ((Z : Set M) * P * D) ⊆
      (C : Set M) * Z * ((P : Set M) * D) := by
    calc
      ((C : Set M) * Z * A) * ((Z : Set M) * P * D) ⊆
          ((C : Set M) * Z * P) * ((Z : Set M) * P * D) :=
        Set.mul_subset_mul_right (Set.mul_subset_mul_left hA)
      _ = (C : Set M) * Z * P * Z * P * D := by simp only [mul_assoc]
      _ = (C : Set M) * Z * P * D := by rw [absorbP]
      _ = (C : Set M) * Z * ((P : Set M) * D) := by simp only [mul_assoc]
  have s₄ : (C : Set M) * Z * ((P : Set M) * D) ⊆
      closure ((C : Set M) * Z * ((Q : Set M) * Z * P)) :=
    left_mul_subset_closure hPD _
  have s₅ : (C : Set M) * Z * ((Q : Set M) * Z * P) ⊆ (Q : Set M) * Z * P := by
    calc
      (C : Set M) * Z * ((Q : Set M) * Z * P) ⊆ (Q : Set M) * Z * ((Q : Set M) * Z * P) :=
        Set.mul_subset_mul_right (Set.mul_subset_mul_right hC)
      _ = (Q : Set M) * ((Z : Set M) * Q) * Z * P := by simp only [mul_assoc]
      _ = (Q : Set M) * ((Q : Set M) * Z) * Z * P := by rw [← hQZ]
      _ = ((Q : Set M) * Q) * ((Z : Set M) * Z) * P := by simp only [mul_assoc]
      _ = (Q : Set M) * Z * P := by rw [coe_mul_coe, coe_mul_coe]
  rw [e₁]
  refine subset_closure_trans s₁ ?_
  rw [e₂]
  exact subset_closure_trans s₂ ((s₃.trans s₄).trans (closure_mono s₅))

end Langlands.Geometry.Building
