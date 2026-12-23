import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationLattice

/-! # Local conditions for rational conjugacy to the quarter turn -/

noncomputable section

open scoped MatrixGroups
open Langlands.Global Matrix SpecialLinearGroup Filter

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

local notation "𝔸f" => FiniteAdeles ℚ
local notation "ϕ" => algebraMap ℚ (FiniteAdeles ℚ)
local notation "ι₀" => Matrix.SpecialLinearGroup.map (n := Fin 2) (algebraMap ℚ (FiniteAdeles ℚ))

/-- Integrality in the standard basis over one finite completion. -/
def IntegralAt (v : FinitePlace ℚ) (x : SL(2, FiniteCompletion ℚ v)) : Prop :=
  ∀ i j, x.1 i j ∈ v.adicCompletionIntegers ℚ

private def eval (v : FinitePlace ℚ) : 𝔸f →+* FiniteCompletion ℚ v where
  toFun z := z v
  map_mul' _ _ := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_zero' := rfl

theorem integralAt_cofinite (x : SL(2, ℚ)) :
    ∀ᶠ v : FinitePlace ℚ in cofinite,
      IntegralAt v (SpecialLinearGroup.map (algebraMap ℚ (FiniteCompletion ℚ v)) x) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (ϕ (x.1 i j)).property

private theorem glue_matrices (g : ∀ v : FinitePlace ℚ, SL(2, FiniteCompletion ℚ v))
    (hg : ∀ᶠ v in cofinite, IntegralAt v (g v)) :
    ∃ X : SL(2, 𝔸f), ∀ v, SpecialLinearGroup.map (eval v) X = g v := by
  let A : Matrix (Fin 2) (Fin 2) 𝔸f := Matrix.of fun i j =>
    ⟨fun v => (g v).1 i j, hg.mono fun v h => h i j⟩
  have he (v : FinitePlace ℚ) : (eval v).mapMatrix A = (g v).1 := rfl
  have hd : A.det = 1 := by
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    change eval v A.det = eval v 1
    rw [RingHom.map_det, he, (g v).property, map_one]
  exact ⟨⟨A, hd⟩, fun v => Subtype.ext (he v)⟩

theorem exists_adelic_integral_conjugate (x : SL(2, ℚ))
    (hl : ∀ v : FinitePlace ℚ, ∃ g : SL(2, FiniteCompletion ℚ v),
      IntegralAt v (g⁻¹ * SpecialLinearGroup.map (algebraMap ℚ (FiniteCompletion ℚ v)) x * g)) :
    ∃ X : SL(2, 𝔸f), IntegralEntries (X⁻¹ * ι₀ x * X) := by
  classical
  let y (v : FinitePlace ℚ) := SpecialLinearGroup.map (algebraMap ℚ (FiniteCompletion ℚ v)) x
  let g (v : FinitePlace ℚ) := if IntegralAt v (y v) then (1 : SL(2, FiniteCompletion ℚ v))
    else (hl v).choose
  have hg : ∀ᶠ v in cofinite, IntegralAt v (g v) := by
    filter_upwards [integralAt_cofinite x] with v hv
    change IntegralAt v (y v) at hv
    rw [show g v = 1 from if_pos hv]
    intro i j
    simp [coe_one, Matrix.one_apply]
    split <;> simp
  obtain ⟨X, hX⟩ := glue_matrices g hg
  refine ⟨X, fun i j => (mem_integralFiniteAdeles ℚ _).mpr fun v => ?_⟩
  have he : SpecialLinearGroup.map (eval v) (ι₀ x) = y v := rfl
  have hv : IntegralAt v (SpecialLinearGroup.map (eval v) (X⁻¹ * ι₀ x * X)) := by
    rw [map_mul, map_mul, map_inv, hX, he]
    by_cases hi : IntegralAt v (y v)
    · simpa only [g, if_pos hi, inv_one, one_mul, mul_one] using hi
    · rw [show g v = (hl v).choose from if_neg hi]
      exact (hl v).choose_spec
  exact hv i j

theorem isConj_rotation_of_local (x : SL(2, ℚ))
    (hl : ∀ v : FinitePlace ℚ, ∃ g : SL(2, FiniteCompletion ℚ v),
      IntegralAt v (g⁻¹ * SpecialLinearGroup.map (algebraMap ℚ (FiniteCompletion ℚ v)) x * g))
    (hr : IsConj (rotation ℝ) (SpecialLinearGroup.map (algebraMap ℚ ℝ) x)) :
    IsConj (rotation ℚ) x := by
  obtain ⟨X, hi⟩ := exists_adelic_integral_conjugate x hl
  exact isConj_rotation_of_adelic x X hi hr

end Langlands.Stabilization.Geometric.Descent.SL2Pair
